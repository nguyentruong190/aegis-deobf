use std::collections::HashMap;
use std::time::Instant;

use egg::{
    define_language, rewrite, Analysis, AstSize, DidMerge, EGraph, Extractor, Id, Pattern, RecExpr,
    Rewrite, Runner, Symbol,
};
use serde::Serialize;

use super::{eval_const_binop, BinOp, Expr, ExprArena, ExprId, UnOp};

define_language! {
    pub enum BitVecLang {
        Const(i64),
        Symbol(Symbol),
        "+" = Add([Id; 2]),
        "-" = Sub([Id; 2]),
        "*" = Mul([Id; 2]),
        "/u" = UDiv([Id; 2]),
        "&" = And([Id; 2]),
        "|" = Or([Id; 2]),
        "^" = Xor([Id; 2]),
        "<<" = Shl([Id; 2]),
        ">>" = Lsr([Id; 2]),
        "asr" = Asr([Id; 2]),
        "==" = Eq([Id; 2]),
        "!=" = Ne([Id; 2]),
        "<u" = Ult([Id; 2]),
        "<=u" = Ule([Id; 2]),
        "<s" = Slt([Id; 2]),
        "<=s" = Sle([Id; 2]),
        "~" = Not(Id),
        "neg" = Neg(Id),
        "zext32" = ZExt32(Id),
        "sext32" = SExt32(Id),
        "zext16" = ZExt16(Id),
        "sext16" = SExt16(Id),
        "zext8" = ZExt8(Id),
        "sext8" = SExt8(Id),
    }
}

#[derive(Default, Clone)]
pub struct ConstantFold;

impl Analysis<BitVecLang> for ConstantFold {
    type Data = Option<i64>;

    fn make(egraph: &mut EGraph<BitVecLang, Self>, enode: &BitVecLang, _id: Id) -> Self::Data {
        let g = |id: Id| egraph[id].data;
        match enode {
            BitVecLang::Const(c) => Some(*c),
            BitVecLang::Symbol(_) => None,
            BitVecLang::Add([a, b]) => Some((g(*a)? as u64).wrapping_add(g(*b)? as u64) as i64),
            BitVecLang::Sub([a, b]) => Some((g(*a)? as u64).wrapping_sub(g(*b)? as u64) as i64),
            BitVecLang::Mul([a, b]) => Some((g(*a)? as u64).wrapping_mul(g(*b)? as u64) as i64),
            BitVecLang::UDiv([a, b]) => {
                let dv = g(*b)? as u64;
                if dv == 0 { None } else { Some(((g(*a)? as u64) / dv) as i64) }
            }
            BitVecLang::And([a, b]) => Some(g(*a)? & g(*b)?),
            BitVecLang::Or([a, b]) => Some(g(*a)? | g(*b)?),
            BitVecLang::Xor([a, b]) => Some(g(*a)? ^ g(*b)?),
            BitVecLang::Shl([a, b]) => Some((g(*a)? as u64).wrapping_shl((g(*b)? as u64 & 63) as u32) as i64),
            BitVecLang::Lsr([a, b]) => Some((g(*a)? as u64).wrapping_shr((g(*b)? as u64 & 63) as u32) as i64),
            BitVecLang::Asr([a, b]) => Some(g(*a)?.wrapping_shr((g(*b)? as u64 & 63) as u32)),
            BitVecLang::Eq([a, b]) => Some(i64::from(g(*a)? == g(*b)?)),
            BitVecLang::Ne([a, b]) => Some(i64::from(g(*a)? != g(*b)?)),
            BitVecLang::Ult([a, b]) => Some(i64::from((g(*a)? as u64) < (g(*b)? as u64))),
            BitVecLang::Ule([a, b]) => Some(i64::from((g(*a)? as u64) <= (g(*b)? as u64))),
            BitVecLang::Slt([a, b]) => Some(i64::from(g(*a)? < g(*b)?)),
            BitVecLang::Sle([a, b]) => Some(i64::from(g(*a)? <= g(*b)?)),
            BitVecLang::Not(a) => Some(!g(*a)?),
            BitVecLang::Neg(a) => Some(g(*a)?.wrapping_neg()),
            BitVecLang::ZExt32(a) => Some((g(*a)? as u32) as i64),
            BitVecLang::SExt32(a) => Some((g(*a)? as i32) as i64),
            BitVecLang::ZExt16(a) => Some((g(*a)? as u16) as i64),
            BitVecLang::SExt16(a) => Some((g(*a)? as i16) as i64),
            BitVecLang::ZExt8(a) => Some((g(*a)? as u8) as i64),
            BitVecLang::SExt8(a) => Some((g(*a)? as i8) as i64),
        }
    }

    fn merge(&mut self, a: &mut Self::Data, b: Self::Data) -> DidMerge {
        match (*a, b) {
            (None, Some(v)) => {
                *a = Some(v);
                DidMerge(true, false)
            }
            (Some(_), None) => DidMerge(false, true),
            _ => DidMerge(false, false),
        }
    }

    fn modify(egraph: &mut EGraph<BitVecLang, Self>, id: Id) {
        if let Some(c) = egraph[id].data {
            let added = egraph.add(BitVecLang::Const(c));
            egraph.union(id, added);
        }
    }
}

pub fn mba_rules() -> Vec<Rewrite<BitVecLang, ConstantFold>> {
    vec![
        // Commutativity
        rewrite!("comm-add"; "(+ ?a ?b)" => "(+ ?b ?a)"),
        rewrite!("comm-mul"; "(* ?a ?b)" => "(* ?b ?a)"),
        rewrite!("comm-and"; "(& ?a ?b)" => "(& ?b ?a)"),
        rewrite!("comm-or"; "(| ?a ?b)" => "(| ?b ?a)"),
        rewrite!("comm-xor"; "(^ ?a ?b)" => "(^ ?b ?a)"),
        // Associativity (normalized to fold constants & nested MBA terms)
        rewrite!("assoc-add-l"; "(+ (+ ?a ?b) ?c)" => "(+ ?a (+ ?b ?c))"),
        rewrite!("assoc-add-r"; "(+ ?a (+ ?b ?c))" => "(+ (+ ?a ?b) ?c)"),
        rewrite!("assoc-xor-l"; "(^ (^ ?a ?b) ?c)" => "(^ ?a (^ ?b ?c))"),
        rewrite!("assoc-and-l"; "(& (& ?a ?b) ?c)" => "(& ?a (& ?b ?c))"),
        rewrite!("assoc-or-l"; "(| (| ?a ?b) ?c)" => "(| ?a (| ?b ?c))"),
        // Arithmetic & Boolean identities
        rewrite!("add-0"; "(+ ?a 0)" => "?a"),
        rewrite!("sub-0"; "(- ?a 0)" => "?a"),
        rewrite!("sub-self"; "(- ?a ?a)" => "0"),
        rewrite!("mul-0"; "(* ?a 0)" => "0"),
        rewrite!("mul-1"; "(* ?a 1)" => "?a"),
        rewrite!("mul-neg1"; "(* ?a -1)" => "(neg ?a)"),
        rewrite!("and-0"; "(& ?a 0)" => "0"),
        rewrite!("and-all1"; "(& ?a -1)" => "?a"),
        rewrite!("and-self"; "(& ?a ?a)" => "?a"),
        rewrite!("and-not-self"; "(& ?a (~ ?a))" => "0"),
        rewrite!("or-0"; "(| ?a 0)" => "?a"),
        rewrite!("or-all1"; "(| ?a -1)" => "-1"),
        rewrite!("or-self"; "(| ?a ?a)" => "?a"),
        rewrite!("or-not-self"; "(| ?a (~ ?a))" => "-1"),
        rewrite!("xor-0"; "(^ ?a 0)" => "?a"),
        rewrite!("xor-all1"; "(^ ?a -1)" => "(~ ?a)"),
        rewrite!("xor-self"; "(^ ?a ?a)" => "0"),
        rewrite!("xor-not-self"; "(^ ?a (~ ?a))" => "-1"),
        rewrite!("xor-cancel"; "(^ (^ ?a ?b) ?b)" => "?a"),
        rewrite!("shl-0"; "(<< ?a 0)" => "?a"),
        rewrite!("lsr-0"; "(>> ?a 0)" => "?a"),
        rewrite!("asr-0"; "(asr ?a 0)" => "?a"),
        rewrite!("not-not"; "(~ (~ ?a))" => "?a"),
        rewrite!("neg-neg"; "(neg (neg ?a))" => "?a"),
        rewrite!("add-neg"; "(+ ?a (neg ?b))" => "(- ?a ?b)"),
        rewrite!("sub-add-cancel"; "(- (+ ?a ?b) ?b)" => "?a"),
        rewrite!("add-sub-cancel"; "(+ (- ?a ?b) ?b)" => "?a"),
        // De Morgan & absorption
        rewrite!("demorgan-and"; "(~ (& (~ ?a) (~ ?b)))" => "(| ?a ?b)"),
        rewrite!("demorgan-or"; "(~ (| (~ ?a) (~ ?b)))" => "(& ?a ?b)"),
        rewrite!("absorb-and-or"; "(& (| ?a ?b) ?a)" => "?a"),
        rewrite!("absorb-or-and"; "(| (& ?a ?b) ?a)" => "?a"),
        // Proven 64-bit Linear MBA identities (covering both *2 and <<1)
        rewrite!("mba-add-xor-and-mul"; "(+ (^ ?a ?b) (* 2 (& ?a ?b)))" => "(+ ?a ?b)"),
        rewrite!("mba-add-xor-and-shl"; "(+ (^ ?a ?b) (<< (& ?a ?b) 1))" => "(+ ?a ?b)"),
        rewrite!("mba-add-or-and"; "(+ (| ?a ?b) (& ?a ?b))" => "(+ ?a ?b)"),
        rewrite!("mba-add-2or-sub-xor"; "(- (* 2 (| ?a ?b)) (^ ?a ?b))" => "(+ ?a ?b)"),
        rewrite!("mba-add-shlor-sub-xor"; "(- (<< (| ?a ?b) 1) (^ ?a ?b))" => "(+ ?a ?b)"),
        rewrite!("mba-sub-not"; "(- (- ?a (~ ?b)) 1)" => "(+ ?a ?b)"),
        rewrite!("mba-not-add-not"; "(~ (+ (~ ?a) ?b))" => "(- ?a ?b)"),
        rewrite!("mba-or-xor-and"; "(+ (^ ?a ?b) (& ?a ?b))" => "(| ?a ?b)"),
        rewrite!("mba-or-xor-and-xor"; "(^ (& ?a ?b) (^ ?a ?b))" => "(| ?a ?b)"),
        rewrite!("mba-and-or-sub-xor"; "(- (| ?a ?b) (^ ?a ?b))" => "(& ?a ?b)"),
        rewrite!("mba-and-add-sub-or"; "(- (+ ?a ?b) (| ?a ?b))" => "(& ?a ?b)"),
        rewrite!("mba-xor-sub-2notand-mul"; "(+ (- ?a ?b) (* 2 (& (~ ?a) ?b)))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-sub-2notand-shl"; "(+ (- ?a ?b) (<< (& (~ ?a) ?b) 1))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-add-sub-2and-mul"; "(- (+ ?a ?b) (* 2 (& ?a ?b)))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-add-sub-2and-shl"; "(- (+ ?a ?b) (<< (& ?a ?b) 1))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-and-notand"; "(& (~ (& ?a ?b)) (| ?a ?b))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-minterms"; "(| (& ?a (~ ?b)) (& (~ ?a) ?b))" => "(^ ?a ?b)"),
        rewrite!("mba-xor-and-or"; "(^ (& ?a ?b) (| ?a ?b))" => "(^ ?a ?b)"),
        rewrite!("mba-and-xor-or"; "(& (^ ?a ?b) (| ?a ?b))" => "(^ ?a ?b)"),
        // Comparison rules
        rewrite!("eq-self"; "(== ?a ?a)" => "1"),
        rewrite!("ne-self"; "(!= ?a ?a)" => "0"),
        rewrite!("ult-self"; "(<u ?a ?a)" => "0"),
        rewrite!("slt-self"; "(<s ?a ?a)" => "0"),
    ]
}

fn to_recexpr(
    arena: &ExprArena,
    id: ExprId,
    rec: &mut RecExpr<BitVecLang>,
    memo: &mut HashMap<ExprId, Id>,
    leaves: &mut HashMap<Symbol, ExprId>,
) -> Id {
    if let Some(&eid) = memo.get(&id) {
        return eid;
    }
    let node = match arena.get(id) {
        Expr::Const(v) => BitVecLang::Const(*v as i64),
        Expr::UnOp(op, a) => {
            let ca = to_recexpr(arena, *a, rec, memo, leaves);
            match op {
                UnOp::Not => BitVecLang::Not(ca),
                UnOp::Neg => BitVecLang::Neg(ca),
                UnOp::ZExt32 => BitVecLang::ZExt32(ca),
                UnOp::SExt32 => BitVecLang::SExt32(ca),
                UnOp::ZExt16 => BitVecLang::ZExt16(ca),
                UnOp::SExt16 => BitVecLang::SExt16(ca),
                UnOp::ZExt8 => BitVecLang::ZExt8(ca),
                UnOp::SExt8 => BitVecLang::SExt8(ca),
            }
        }
        Expr::BinOp(op, a, b) if !matches!(op, BinOp::SDiv | BinOp::Ror) => {
            let ca = to_recexpr(arena, *a, rec, memo, leaves);
            let cb = to_recexpr(arena, *b, rec, memo, leaves);
            match op {
                BinOp::Add => BitVecLang::Add([ca, cb]),
                BinOp::Sub => BitVecLang::Sub([ca, cb]),
                BinOp::Mul => BitVecLang::Mul([ca, cb]),
                BinOp::UDiv => BitVecLang::UDiv([ca, cb]),
                BinOp::And => BitVecLang::And([ca, cb]),
                BinOp::Or => BitVecLang::Or([ca, cb]),
                BinOp::Xor => BitVecLang::Xor([ca, cb]),
                BinOp::Shl => BitVecLang::Shl([ca, cb]),
                BinOp::Lsr => BitVecLang::Lsr([ca, cb]),
                BinOp::Asr => BitVecLang::Asr([ca, cb]),
                BinOp::Eq => BitVecLang::Eq([ca, cb]),
                BinOp::Ne => BitVecLang::Ne([ca, cb]),
                BinOp::Ult => BitVecLang::Ult([ca, cb]),
                BinOp::Ule => BitVecLang::Ule([ca, cb]),
                BinOp::Slt => BitVecLang::Slt([ca, cb]),
                BinOp::Sle => BitVecLang::Sle([ca, cb]),
                BinOp::SDiv | BinOp::Ror => unreachable!(),
            }
        }
        _ => {
            let sym_name = format!("__leaf_{}", id.0);
            let sym = Symbol::from(sym_name.as_str());
            leaves.insert(sym, id);
            BitVecLang::Symbol(sym)
        }
    };
    let eid = rec.add(node);
    memo.insert(id, eid);
    eid
}

fn from_recexpr(
    rec: &RecExpr<BitVecLang>,
    id: Id,
    arena: &mut ExprArena,
    leaves: &HashMap<Symbol, ExprId>,
    memo: &mut HashMap<Id, ExprId>,
) -> ExprId {
    if let Some(&out) = memo.get(&id) {
        return out;
    }
    let expr_id = match &rec[id] {
        BitVecLang::Const(c) => arena.const_u64(*c as u64),
        BitVecLang::Symbol(sym) => {
            if let Some(&orig) = leaves.get(sym) {
                orig
            } else {
                arena.unknown(sym.as_str())
            }
        }
        BitVecLang::Not(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::Not, ca)
        }
        BitVecLang::Neg(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::Neg, ca)
        }
        BitVecLang::ZExt32(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::ZExt32, ca)
        }
        BitVecLang::SExt32(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::SExt32, ca)
        }
        BitVecLang::ZExt16(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::ZExt16, ca)
        }
        BitVecLang::SExt16(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::SExt16, ca)
        }
        BitVecLang::ZExt8(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::ZExt8, ca)
        }
        BitVecLang::SExt8(a) => {
            let ca = from_recexpr(rec, *a, arena, leaves, memo);
            arena.unop(UnOp::SExt8, ca)
        }
        other => {
            let (op, [a, b]) = match other {
                BitVecLang::Add(p) => (BinOp::Add, *p),
                BitVecLang::Sub(p) => (BinOp::Sub, *p),
                BitVecLang::Mul(p) => (BinOp::Mul, *p),
                BitVecLang::UDiv(p) => (BinOp::UDiv, *p),
                BitVecLang::And(p) => (BinOp::And, *p),
                BitVecLang::Or(p) => (BinOp::Or, *p),
                BitVecLang::Xor(p) => (BinOp::Xor, *p),
                BitVecLang::Shl(p) => (BinOp::Shl, *p),
                BitVecLang::Lsr(p) => (BinOp::Lsr, *p),
                BitVecLang::Asr(p) => (BinOp::Asr, *p),
                BitVecLang::Eq(p) => (BinOp::Eq, *p),
                BitVecLang::Ne(p) => (BinOp::Ne, *p),
                BitVecLang::Ult(p) => (BinOp::Ult, *p),
                BitVecLang::Ule(p) => (BinOp::Ule, *p),
                BitVecLang::Slt(p) => (BinOp::Slt, *p),
                BitVecLang::Sle(p) => (BinOp::Sle, *p),
                _ => unreachable!(),
            };
            let ca = from_recexpr(rec, a, arena, leaves, memo);
            let cb = from_recexpr(rec, b, arena, leaves, memo);
            arena.binop(op, ca, cb)
        }
    };
    memo.insert(id, expr_id);
    expr_id
}

pub fn simplify_recexpr(expr: &RecExpr<BitVecLang>) -> (RecExpr<BitVecLang>, usize, usize) {
    let before_cost = expr.as_ref().len();
    let runner = Runner::default()
        .with_iter_limit(12)
        .with_node_limit(600)
        .with_expr(expr)
        .run(&mba_rules());
    let root = runner.roots[0];
    let extractor = Extractor::new(&runner.egraph, AstSize);
    let (best_cost, best) = extractor.find_best(root);
    (best, before_cost, best_cost)
}

pub fn simplify_expr(arena: &mut ExprArena, id: ExprId) -> ExprId {
    match arena.get(id) {
        Expr::Const(_) | Expr::Reg(_) | Expr::Temp(_) | Expr::Unknown(_) => return id,
        Expr::Load { addr, bytes, signed } => {
            let a = *addr;
            let b = *bytes;
            let s = *signed;
            let simp_a = simplify_expr(arena, a);
            return arena.load(simp_a, b, s);
        }
        Expr::Select(c, t, f) => {
            let (c, t, f) = (*c, *t, *f);
            let sc = simplify_expr(arena, c);
            let st = simplify_expr(arena, t);
            let sf = simplify_expr(arena, f);
            return arena.select(sc, st, sf);
        }
        Expr::Intrinsic { op, args } => {
            let op_name = op.clone();
            let raw_args = args.clone();
            let simp_args: Vec<ExprId> = raw_args
                .into_iter()
                .map(|a| simplify_expr(arena, a))
                .collect();
            return arena.intrinsic(op_name, simp_args);
        }
        _ => {}
    }

    let mut rec = RecExpr::default();
    let mut to_memo = HashMap::new();
    let mut leaves = HashMap::new();
    to_recexpr(arena, id, &mut rec, &mut to_memo, &mut leaves);
    let (best, _, _) = simplify_recexpr(&rec);
    let mut from_memo = HashMap::new();
    let root = Id::from(best.as_ref().len() - 1);
    from_recexpr(&best, root, arena, &leaves, &mut from_memo)
}

#[derive(Debug, Clone, Serialize)]
pub struct MbaSimplifyResult {
    pub input: String,
    pub simplified: String,
    pub ast_nodes_before: usize,
    pub ast_nodes_after: usize,
    pub elapsed_us: u128,
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Num(i64),
    Ident(String),
    LParen,
    RParen,
    Op(String),
}

fn tokenize_infix(s: &str) -> Result<Vec<Tok>, String> {
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if ch == '(' {
            out.push(Tok::LParen);
            i += 1;
        } else if ch == ')' {
            out.push(Tok::RParen);
            i += 1;
        } else if ch.is_ascii_digit() {
            let start = i;
            if s[i..].starts_with("0x") || s[i..].starts_with("0X") {
                i += 2;
                while i < bytes.len() && (bytes[i] as char).is_ascii_hexdigit() {
                    i += 1;
                }
                let v = u64::from_str_radix(&s[start + 2..i], 16)
                    .map_err(|e| format!("invalid hex literal: {e}"))?;
                out.push(Tok::Num(v as i64));
            } else {
                while i < bytes.len() && (bytes[i] as char).is_ascii_digit() {
                    i += 1;
                }
                let v: i64 = match s[start..i].parse::<i64>() {
                    Ok(signed_v) => signed_v,
                    Err(_) => {
                        let unsigned_v: u64 = s[start..i]
                            .parse()
                            .map_err(|e| format!("invalid integer literal: {e}"))?;
                        unsigned_v as i64
                    }
                };
                out.push(Tok::Num(v));
            }
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] as char == '_') {
                i += 1;
            }
            out.push(Tok::Ident(s[start..i].to_string()));
        } else if s[i..].starts_with("<<")
            || s[i..].starts_with(">>")
            || s[i..].starts_with("==")
            || s[i..].starts_with("!=")
            || s[i..].starts_with("<=")
            || s[i..].starts_with(">=")
        {
            out.push(Tok::Op(s[i..i + 2].to_string()));
            i += 2;
        } else if s[i..].starts_with("<u") || s[i..].starts_with("<s") {
            out.push(Tok::Op(s[i..i + 2].to_string()));
            i += 2;
        } else if "+-*&|^~<>".contains(ch) {
            out.push(Tok::Op(ch.to_string()));
            i += 1;
        } else if ch == '!' && !s[i..].starts_with("!=") {
            out.push(Tok::Op("!".to_string()));
            i += 1;
        } else {
            return Err(format!("unexpected character {ch:?} at byte {i}"));
        }
    }
    Ok(out)
}

struct InfixParser {
    toks: Vec<Tok>,
    pos: usize,
    rec: RecExpr<BitVecLang>,
}

impl InfixParser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_bp(&mut self, min_bp: u8) -> Result<Id, String> {
        let mut lhs = match self.next() {
            Some(Tok::Num(n)) => self.rec.add(BitVecLang::Const(n)),
            Some(Tok::Ident(name)) => self.rec.add(BitVecLang::Symbol(Symbol::from(name.as_str()))),
            Some(Tok::LParen) => {
                let inner = self.parse_bp(0)?;
                match self.next() {
                    Some(Tok::RParen) => inner,
                    _ => return Err("expected ')'".to_string()),
                }
            }
            Some(Tok::Op(ref op)) if op == "~" || op == "!" => {
                let rhs = self.parse_bp(15)?;
                self.rec.add(BitVecLang::Not(rhs))
            }
            Some(Tok::Op(ref op)) if op == "-" => {
                let rhs = self.parse_bp(15)?;
                if let BitVecLang::Const(c) = self.rec[rhs] {
                    self.rec.add(BitVecLang::Const(c.wrapping_neg()))
                } else {
                    self.rec.add(BitVecLang::Neg(rhs))
                }
            }
            other => return Err(format!("unexpected token: {other:?}")),
        };

        while let Some(Tok::Op(op)) = self.peek().cloned() {
            let (l_bp, r_bp) = match op.as_str() {
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "<u" | "<s" => (1, 2),
                "|" => (3, 4),
                "^" => (5, 6),
                "&" => (7, 8),
                "<<" | ">>" => (9, 10),
                "+" | "-" => (11, 12),
                "*" => (13, 14),
                _ => break,
            };
            if l_bp < min_bp {
                break;
            }
            self.pos += 1;
            let rhs = self.parse_bp(r_bp)?;
            let node = match op.as_str() {
                "+" => BitVecLang::Add([lhs, rhs]),
                "-" => BitVecLang::Sub([lhs, rhs]),
                "*" => BitVecLang::Mul([lhs, rhs]),
                "&" => BitVecLang::And([lhs, rhs]),
                "|" => BitVecLang::Or([lhs, rhs]),
                "^" => BitVecLang::Xor([lhs, rhs]),
                "<<" => BitVecLang::Shl([lhs, rhs]),
                ">>" => BitVecLang::Lsr([lhs, rhs]),
                "==" => BitVecLang::Eq([lhs, rhs]),
                "!=" => BitVecLang::Ne([lhs, rhs]),
                "<" | "<u" => BitVecLang::Ult([lhs, rhs]),
                "<=" => BitVecLang::Ule([lhs, rhs]),
                ">" => BitVecLang::Ult([rhs, lhs]),
                ">=" => BitVecLang::Ule([rhs, lhs]),
                "<s" => BitVecLang::Slt([lhs, rhs]),
                _ => unreachable!(),
            };
            lhs = self.rec.add(node);
        }
        Ok(lhs)
    }
}

fn format_recexpr_infix(rec: &RecExpr<BitVecLang>, id: Id) -> String {
    match &rec[id] {
        BitVecLang::Const(c) => format!("{c}"),
        BitVecLang::Symbol(s) => s.to_string(),
        BitVecLang::Not(a) => format!("~{}", format_recexpr_infix(rec, *a)),
        BitVecLang::Neg(a) => format!("-{}", format_recexpr_infix(rec, *a)),
        BitVecLang::ZExt32(a) => format!("(uint32_t){}", format_recexpr_infix(rec, *a)),
        BitVecLang::SExt32(a) => format!("(int32_t){}", format_recexpr_infix(rec, *a)),
        BitVecLang::ZExt16(a) => format!("(uint16_t){}", format_recexpr_infix(rec, *a)),
        BitVecLang::SExt16(a) => format!("(int16_t){}", format_recexpr_infix(rec, *a)),
        BitVecLang::ZExt8(a) => format!("(uint8_t){}", format_recexpr_infix(rec, *a)),
        BitVecLang::SExt8(a) => format!("(int8_t){}", format_recexpr_infix(rec, *a)),
        other => {
            let (sym, [a, b]) = match other {
                BitVecLang::Add(p) => ("+", *p),
                BitVecLang::Sub(p) => ("-", *p),
                BitVecLang::Mul(p) => ("*", *p),
                BitVecLang::UDiv(p) => ("/u", *p),
                BitVecLang::And(p) => ("&", *p),
                BitVecLang::Or(p) => ("|", *p),
                BitVecLang::Xor(p) => ("^", *p),
                BitVecLang::Shl(p) => ("<<", *p),
                BitVecLang::Lsr(p) => (">>", *p),
                BitVecLang::Asr(p) => (">>s", *p),
                BitVecLang::Eq(p) => ("==", *p),
                BitVecLang::Ne(p) => ("!=", *p),
                BitVecLang::Ult(p) => ("<u", *p),
                BitVecLang::Ule(p) => ("<=u", *p),
                BitVecLang::Slt(p) => ("<s", *p),
                BitVecLang::Sle(p) => ("<=s", *p),
                _ => unreachable!(),
            };
            let la = format_recexpr_infix(rec, a);
            let rb = format_recexpr_infix(rec, b);
            format!("{la} {sym} {rb}")
        }
    }
}

pub fn simplify_mba_str(input: &str) -> Result<MbaSimplifyResult, String> {
    let t0 = Instant::now();
    let trimmed = input.trim();
    let rec: RecExpr<BitVecLang> = if trimmed.starts_with('(')
        && trimmed
            .split_whitespace()
            .next()
            .is_some_and(|w| matches!(w, "(+" | "(-" | "(*" | "(&" | "(|" | "(^" | "(<<" | "(>>" | "(~"))
    {
        trimmed.parse().map_err(|e| format!("invalid s-expr: {e}"))?
    } else {
        let toks = tokenize_infix(trimmed)?;
        let mut parser = InfixParser {
            toks,
            pos: 0,
            rec: RecExpr::default(),
        };
        parser.parse_bp(0)?;
        if parser.pos != parser.toks.len() {
            return Err("unexpected trailing tokens in expression".to_string());
        }
        parser.rec
    };

    let (best, before, after) = simplify_recexpr(&rec);
    let root = Id::from(best.as_ref().len() - 1);
    let simplified = format_recexpr_infix(&best, root);

    Ok(MbaSimplifyResult {
        input: input.to_string(),
        simplified,
        ast_nodes_before: before,
        ast_nodes_after: after,
        elapsed_us: t0.elapsed().as_micros(),
    })
}

pub fn parse_expr_str(arena: &mut ExprArena, input: &str) -> Result<ExprId, String> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err("empty expression".to_string());
    }
    let toks = tokenize_infix(trimmed)?;
    let mut parser = InfixParser {
        toks,
        pos: 0,
        rec: RecExpr::default(),
    };
    let root = parser.parse_bp(0)?;
    if parser.pos != parser.toks.len() {
        return Err("unexpected trailing tokens in expression".to_string());
    }
    let leaves = HashMap::new();
    let mut memo = HashMap::new();
    Ok(from_recexpr(&parser.rec, root, arena, &leaves, &mut memo))
}

#[allow(dead_code)]
fn _keep_pattern_import(_: Pattern<BitVecLang>) {}
#[allow(dead_code)]
fn _keep_eval_import() {
    let _ = eval_const_binop(BinOp::Add, 1, 2);
}
