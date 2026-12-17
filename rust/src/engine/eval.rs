use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::Read;
use std::path::Path;

use flate2::read::GzDecoder;
use serde::Serialize;
use serde_json::Value;

#[derive(Debug, Clone, Serialize)]
pub struct CfgEvalSideStats {
    pub path: String,
    pub node_count: usize,
    pub edge_count: usize,
    pub instruction_count: usize,
    pub cyclomatic_complexity: isize,
}

#[derive(Debug, Clone, Serialize)]
pub struct CfgEvalReport {
    pub recovered: CfgEvalSideStats,
    pub reference: CfgEvalSideStats,
    pub exact_node_match: bool,
    pub exact_edge_match: bool,
    pub ged_approx: usize,
    pub cfg_similarity: f64,
    pub degree_similarity: f64,
    pub wl_similarity: f64,
    pub instruction_reduction_ratio: f64,
    pub block_reduction_ratio: f64,
}

struct LoadedCfg {
    adj: HashMap<String, Vec<String>>,
    nodes: Vec<String>,
    edge_count: usize,
    ins_count: usize,
}

fn load_dump_graph(path: &Path) -> Result<LoadedCfg, String> {
    let f = File::open(path).map_err(|e| format!("failed to open {}: {e}", path.display()))?;
    let mut decoder = GzDecoder::new(f);
    let mut text = String::new();
    decoder
        .read_to_string(&mut text)
        .map_err(|e| format!("failed to decompress {}: {e}", path.display()))?;
    let doc: Value = serde_json::from_str(&text)
        .map_err(|e| format!("invalid JSON in {}: {e}", path.display()))?;

    let nodes_val = doc
        .get("nodes")
        .and_then(|v| v.as_array())
        .ok_or_else(|| format!("missing 'nodes' array in {}", path.display()))?;

    let mut nodes = Vec::with_capacity(nodes_val.len());
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut ins_count = 0usize;
    for n in nodes_val {
        let key = n
            .get("key")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "node missing string 'key'".to_string())?
            .to_string();
        nodes.push(key.clone());
        adj.entry(key).or_default();
        if let Some(ins) = n.get("instruction_addrs").and_then(|v| v.as_array()) {
            ins_count += ins.len();
        }
    }

    let mut edge_count = 0usize;
    if let Some(edges) = doc.get("edges").and_then(|v| v.as_array()) {
        for e in edges {
            let Some(src) = e.get("src").and_then(|v| v.as_str()) else { continue };
            let Some(dst) = e.get("dst").and_then(|v| v.as_str()) else { continue };
            adj.entry(src.to_string()).or_default().push(dst.to_string());
            edge_count += 1;
        }
    }

    Ok(LoadedCfg {
        adj,
        nodes,
        edge_count,
        ins_count,
    })
}

fn wl_histogram(g: &LoadedCfg, iters: usize) -> BTreeMap<String, usize> {
    let mut indeg: HashMap<&str, usize> = HashMap::new();
    for src in &g.nodes {
        indeg.entry(src.as_str()).or_insert(0);
        if let Some(dsts) = g.adj.get(src) {
            for d in dsts {
                *indeg.entry(d.as_str()).or_insert(0) += 1;
            }
        }
    }
    let mut labels: HashMap<String, String> = HashMap::new();
    for n in &g.nodes {
        let out_d = g.adj.get(n).map_or(0, Vec::len);
        let in_d = indeg.get(n.as_str()).copied().unwrap_or(0);
        labels.insert(n.clone(), format!("i{in_d}_o{out_d}"));
    }

    let mut hist = BTreeMap::new();
    for l in labels.values() {
        *hist.entry(format!("0:{l}")).or_insert(0) += 1;
    }

    for iter in 1..=iters {
        let mut next = HashMap::new();
        for n in &g.nodes {
            let mut neigh: Vec<String> = g
                .adj
                .get(n)
                .map(|ds| ds.iter().filter_map(|d| labels.get(d).cloned()).collect())
                .unwrap_or_default();
            neigh.sort();
            let nl = format!("{}|[{}]", labels[n], neigh.join(","));
            *hist.entry(format!("{iter}:{nl}")).or_insert(0) += 1;
            next.insert(n.clone(), nl);
        }
        labels = next;
    }
    hist
}

fn multiset_jaccard(a: &BTreeMap<String, usize>, b: &BTreeMap<String, usize>) -> f64 {
    let mut keys: HashSet<&String> = a.keys().collect();
    keys.extend(b.keys());
    if keys.is_empty() {
        return 1.0;
    }
    let mut inter = 0usize;
    let mut union = 0usize;
    for k in keys {
        let ca = a.get(k).copied().unwrap_or(0);
        let cb = b.get(k).copied().unwrap_or(0);
        inter += ca.min(cb);
        union += ca.max(cb);
    }
    if union == 0 {
        1.0
    } else {
        (inter as f64) / (union as f64)
    }
}

pub fn evaluate_cfg_dumps(recovered_path: &Path, reference_path: &Path) -> Result<CfgEvalReport, String> {
    let rec = load_dump_graph(recovered_path)?;
    let ref_g = load_dump_graph(reference_path)?;

    let deg_a = wl_histogram(&rec, 0);
    let deg_b = wl_histogram(&ref_g, 0);
    let wl_a = wl_histogram(&rec, 2);
    let wl_b = wl_histogram(&ref_g, 2);

    let deg_sim = multiset_jaccard(&deg_a, &deg_b);
    let wl_sim = multiset_jaccard(&wl_a, &wl_b);

    let mut label_diff = 0usize;
    let mut all_k: HashSet<&String> = deg_a.keys().collect();
    all_k.extend(deg_b.keys());
    for k in all_k {
        let ca = deg_a.get(k).copied().unwrap_or(0);
        let cb = deg_b.get(k).copied().unwrap_or(0);
        label_diff += ca.abs_diff(cb);
    }
    let ged_approx = (label_diff / 2)
        + rec.nodes.len().abs_diff(ref_g.nodes.len())
        + rec.edge_count.abs_diff(ref_g.edge_count);

    let round4 = |x: f64| (x * 10_000.0).round() / 10_000.0;
    let sim = round4(0.35 * deg_sim + 0.65 * wl_sim);

    let ins_red = if ref_g.ins_count == 0 {
        0.0
    } else {
        round4((ref_g.ins_count as f64 - rec.ins_count as f64) / (ref_g.ins_count as f64))
    };
    let blk_red = if ref_g.nodes.is_empty() {
        0.0
    } else {
        round4((ref_g.nodes.len() as f64 - rec.nodes.len() as f64) / (ref_g.nodes.len() as f64))
    };

    Ok(CfgEvalReport {
        recovered: CfgEvalSideStats {
            path: recovered_path.to_string_lossy().into_owned(),
            node_count: rec.nodes.len(),
            edge_count: rec.edge_count,
            instruction_count: rec.ins_count,
            cyclomatic_complexity: (rec.edge_count as isize) - (rec.nodes.len() as isize) + 2,
        },
        reference: CfgEvalSideStats {
            path: reference_path.to_string_lossy().into_owned(),
            node_count: ref_g.nodes.len(),
            edge_count: ref_g.edge_count,
            instruction_count: ref_g.ins_count,
            cyclomatic_complexity: (ref_g.edge_count as isize) - (ref_g.nodes.len() as isize) + 2,
        },
        exact_node_match: rec.nodes.len() == ref_g.nodes.len(),
        exact_edge_match: rec.edge_count == ref_g.edge_count,
        ged_approx,
        cfg_similarity: sim,
        degree_similarity: round4(deg_sim),
        wl_similarity: round4(wl_sim),
        instruction_reduction_ratio: ins_red,
        block_reduction_ratio: blk_red,
    })
}
