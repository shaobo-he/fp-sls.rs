//! A hash-consed DAG representation of the scored formula.
//!
//! z3's `simplify` can emit a heavily-shared formula via `let` (e.g. `sin2.c.125`
//! is ~1.2M Sexp nodes). The Sexp preprocessing pipeline deep-clones such a tree
//! several times — hundreds of MB per clone — which OOMs. This module builds the
//! formula *once* into a compact node array, resolving `let`s into shared node
//! ids (never expanding the tree) and folding constants during construction.
//!
//! Scoring caches a [`Value`] per term node and a [`Rational`] per boolean node,
//! evaluating each node once (bottom-up: nodes are stored children-before-parents).
//! A move then recomputes only the nodes that depend on the changed variable (see
//! [`Dag::try_move`]). The result is identical to the recursive
//! [`crate::score::score`] — verified by the tests at the bottom.

use crate::data::bitvec::BitVec;
use crate::data::fp::{rounding_mode, FloatingPoint};
use crate::data::value::{Assignment, Value};
use crate::parsing::parse::Type;
use crate::rng::Rng;
use crate::score::{score_atom, score_bool_value, ScoreNum};
use crate::sexp::Sexp;
use rug::float::Round;
use rug::{Integer, Rational};
use std::collections::HashMap;

type Id = u32;
/// Index of a variable in a [`Dag`].
pub type VarId = u32;

/// Term-level operation (mirrors the cases of `eval::eval_list`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    BvNeg,
    BvAdd,
    BvSub,
    BvMul,
    BvUdiv,
    BvUrem,
    BvNot,
    BvAnd,
    BvOr,
    FpNeg,
    FpAbs,
    FpAdd(RM),
    FpSub(RM),
    FpMul(RM),
    FpDiv(RM),
    FpSqrt(RM),
    FpIsNormal,
    FpIsSubnormal,
    FpIsZero,
    FpIsPositive,
    FpIsNaN,
    FpIsInfinite,
    ToFp(RM, u32, u32),
}

/// A `Hash`-able stand-in for `rug::float::Round`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct RM(u8);
impl RM {
    fn of(r: Round) -> RM {
        RM(match r {
            Round::Nearest => 0,
            Round::Zero => 1,
            Round::Up => 2,
            Round::Down => 3,
            _ => 4, // AwayZero
        })
    }
    fn round(self) -> Round {
        match self.0 {
            0 => Round::Nearest,
            1 => Round::Zero,
            2 => Round::Up,
            3 => Round::Down,
            _ => Round::AwayZero,
        }
    }
}

/// Binary atom kind (mirrors the scorable predicates of `score::score`).
#[derive(Clone, Copy)]
enum Atom {
    Eq,
    BvUlt,
    FpLt,
    FpLeq,
    FpGt,
    FpGeq,
    FpEq,
}
impl Atom {
    fn from_head(h: &str) -> Option<Atom> {
        Some(match h {
            "=" => Atom::Eq,
            "bvult" => Atom::BvUlt,
            "fp.lt" => Atom::FpLt,
            "fp.leq" => Atom::FpLeq,
            "fp.gt" => Atom::FpGt,
            "fp.geq" => Atom::FpGeq,
            "fp.eq" => Atom::FpEq,
            _ => return None,
        })
    }
    fn head(self) -> &'static str {
        match self {
            Atom::Eq => "=",
            Atom::BvUlt => "bvult",
            Atom::FpLt => "fp.lt",
            Atom::FpLeq => "fp.leq",
            Atom::FpGt => "fp.gt",
            Atom::FpGeq => "fp.geq",
            Atom::FpEq => "fp.eq",
        }
    }
}

enum Node {
    // ----- term nodes (produce a Value) -----
    Const(Value),
    Var(u32), // index into `vars`
    Term(Op, Vec<Id>),
    Ite(Id, Id, Id), // term-level if-then-else: boolean cond, then/else term children
    // ----- boolean nodes (produce a score) -----
    True,
    False,
    And(Vec<Id>),
    Or(Vec<Id>),
    Pred(Atom, bool, Id, Id), // kind, negated, term children
    BoolTerm(bool, Id),           // bare boolean term (width-1 BV), negated or not
}

impl Node {
    /// Whether the node has a value (otherwise it has a score).
    fn is_term(&self) -> bool {
        matches!(self, Node::Const(_) | Node::Var(_) | Node::Term(..) | Node::Ite(..))
    }

    fn for_each_child(&self, mut f: impl FnMut(Id)) {
        match self {
            Node::Const(_) | Node::Var(_) | Node::True | Node::False => {}
            Node::Term(_, ch) | Node::And(ch) | Node::Or(ch) => ch.iter().for_each(|&k| f(k)),
            Node::Ite(c, a, b) => [*c, *a, *b].into_iter().for_each(f),
            Node::Pred(_, _, a, b) => [*a, *b].into_iter().for_each(f),
            Node::BoolTerm(_, t) => f(*t),
        }
    }
}

pub struct Dag {
    nodes: Vec<Node>,
    roots: Vec<Id>,            // top-level asserts
    vars: Vec<String>,         // var index -> name
    assert_vars: Vec<Vec<u32>>, // per assert: the var indices it depends on (sorted)
    var_nodes: Vec<Id>,         // var index -> its node
    live: Vec<bool>,            // per node: whether some assert depends on it
    parents: Vec<Vec<Id>>,      // per node: the live nodes that use it
    asserts_at: Vec<Vec<u32>>,  // per node: the asserts it is the root of
    node_vars: Vec<Vec<u64>>,   // per node: bit set of the variables it depends on
}

/// The value and score of every node under one assignment. A move is scored by
/// [`Dag::try_move`], which recomputes only the nodes that change and then
/// restores them.
pub struct Scorer<S> {
    val: Vec<Option<Value>>,
    scr: Vec<Option<S>>,
    /// Score of each assert.
    scores: Vec<S>,
    /// Bit set of the nodes that the current move still has to recompute.
    dirty: Vec<u64>,
    undo_val: Vec<(Id, Option<Value>)>,
    undo_scr: Vec<(Id, Option<S>)>,
    undo_scores: Vec<(usize, S)>,
}

impl<S> Scorer<S> {
    /// Per-assert scores.
    pub fn scores(&self) -> &[S] {
        &self.scores
    }

    /// The asserts whose score the move being tried changes, with their old scores.
    pub fn changed_scores(&self) -> &[(usize, S)] {
        &self.undo_scores
    }
}

/// `let` scope: term bindings map to a shared node id; boolean bindings are kept
/// as their (already-built- id) — but because boolean lets need NNF polarity,
/// they are stored as the original Sexp and re-built at each use.
#[derive(Clone, Default)]
struct Scope {
    term: HashMap<String, Id>,
    boolean: HashMap<String, Sexp>,
}

// hash-cons key for term Op / Var nodes
#[derive(PartialEq, Eq, Hash)]
enum Key {
    Var(u32),
    Op(Op, Vec<Id>),
}

struct Builder {
    nodes: Vec<Node>,
    intern: HashMap<Key, Id>,
    vars: Vec<String>,
    var_idx: HashMap<String, u32>,
}

impl Builder {
    fn push(&mut self, n: Node) -> Id {
        let id = self.nodes.len() as Id;
        self.nodes.push(n);
        id
    }

    fn intern(&mut self, key: Key, make: Node) -> Id {
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let id = self.push(make);
        self.intern.insert(key, id);
        id
    }

    fn var(&mut self, name: &str) -> Id {
        let idx = match self.var_idx.get(name) {
            Some(&i) => i,
            None => {
                let i = self.vars.len() as u32;
                self.vars.push(name.to_string());
                self.var_idx.insert(name.to_string(), i);
                i
            }
        };
        self.intern(Key::Var(idx), Node::Var(idx))
    }

    fn op(&mut self, op: Op, children: Vec<Id>) -> Id {
        self.intern(Key::Op(op, children.clone()), Node::Term(op, children))
    }

    // ---------- term construction ----------

    fn build_term(&mut self, s: &Sexp, scope: &Scope) -> Id {
        match s {
            Sexp::BV(b) => self.push(Node::Const(Value::BV(b.clone()))),
            Sexp::FP(f) => self.push(Node::Const(Value::FP(f.clone()))),
            Sexp::Sym(name) => {
                if let Some(&id) = scope.term.get(name) {
                    id
                } else {
                    self.var(name)
                }
            }
            Sexp::Int(_) => panic!("bare numeral in term position: {s}"),
            Sexp::List(items) => self.build_term_list(items, scope),
        }
    }

    fn build_term_list(&mut self, items: &[Sexp], scope: &Scope) -> Id {
        // let (term-level)
        if items[0].is_sym("let") {
            let (inner, _) = self.with_lets(items, scope);
            return self.build_term(&items[2], &inner);
        }
        // constant folds (replicating transform::remove_const_bv2fp / remove_fpconst)
        if let Some(v) = fold_const(items) {
            return self.push(Node::Const(v));
        }
        // ((_ to_fp e s) rm op)
        if let Sexp::List(h) = &items[0] {
            if h.len() == 4 && h[0].is_sym("_") && h[1].is_sym("to_fp") && items.len() == 3 {
                let e = h[2].as_u32().expect("to_fp exp");
                let s = h[3].as_u32().expect("to_fp sig");
                let r = RM::of(rm(&items[1]));
                let c = self.build_term(&items[2], scope);
                return self.op(Op::ToFp(r, e, s), vec![c]);
            }
            panic!("unsupported term head: {}", items[0]);
        }
        let head = items[0].as_sym().expect("term operator");
        // term-level if-then-else: condition is boolean, the two branches are terms
        if head == "ite" {
            let cond = self.build_bool(&items[1], false, scope);
            let a = self.build_term(&items[2], scope);
            let b = self.build_term(&items[3], scope);
            return self.push(Node::Ite(cond, a, b));
        }
        let child = |b: &mut Self, i: usize| b.build_term(&items[i], scope);
        let (op, kids): (Op, Vec<Id>) = match head {
            "bvneg" => (Op::BvNeg, vec![child(self, 1)]),
            "bvadd" => (Op::BvAdd, vec![child(self, 1), child(self, 2)]),
            "bvsub" => (Op::BvSub, vec![child(self, 1), child(self, 2)]),
            "bvmul" => (Op::BvMul, vec![child(self, 1), child(self, 2)]),
            "bvudiv" => (Op::BvUdiv, vec![child(self, 1), child(self, 2)]),
            "bvurem" => (Op::BvUrem, vec![child(self, 1), child(self, 2)]),
            "bvnot" => (Op::BvNot, vec![child(self, 1)]),
            "bvand" => (Op::BvAnd, vec![child(self, 1), child(self, 2)]),
            "bvor" => (Op::BvOr, vec![child(self, 1), child(self, 2)]),
            "fp.neg" => (Op::FpNeg, vec![child(self, 1)]),
            "fp.abs" => (Op::FpAbs, vec![child(self, 1)]),
            "fp.add" => (Op::FpAdd(RM::of(rm(&items[1]))), vec![child(self, 2), child(self, 3)]),
            "fp.sub" => (Op::FpSub(RM::of(rm(&items[1]))), vec![child(self, 2), child(self, 3)]),
            "fp.mul" => (Op::FpMul(RM::of(rm(&items[1]))), vec![child(self, 2), child(self, 3)]),
            "fp.div" => (Op::FpDiv(RM::of(rm(&items[1]))), vec![child(self, 2), child(self, 3)]),
            "fp.sqrt" => (Op::FpSqrt(RM::of(rm(&items[1]))), vec![child(self, 2)]),
            "fp.isNormal" => (Op::FpIsNormal, vec![child(self, 1)]),
            "fp.isSubnormal" => (Op::FpIsSubnormal, vec![child(self, 1)]),
            "fp.isZero" => (Op::FpIsZero, vec![child(self, 1)]),
            "fp.isPositive" => (Op::FpIsPositive, vec![child(self, 1)]),
            "fp.isNaN" => (Op::FpIsNaN, vec![child(self, 1)]),
            "fp.isInfinite" => (Op::FpIsInfinite, vec![child(self, 1)]),
            _ => panic!("unsupported term operation: {head}"),
        };
        self.op(op, kids)
    }

    /// Process a `(let (bindings) body)` head, returning the extended scope.
    fn with_lets(&mut self, items: &[Sexp], scope: &Scope) -> (Scope, ()) {
        let bindings = items[1].as_list().expect("let bindings");
        let mut inner = scope.clone();
        for b in bindings {
            let pair = b.as_list().expect("binding pair");
            let name = pair[0].as_sym().expect("binding name").to_string();
            if is_boolean(&pair[1], &inner) {
                inner.boolean.insert(name, pair[1].clone());
            } else {
                let id = self.build_term(&pair[1], &inner);
                inner.term.insert(name, id);
            }
        }
        (inner, ())
    }

    // ---------- boolean construction (NNF: `neg` pushed to atoms) ----------

    fn build_bool(&mut self, s: &Sexp, neg: bool, scope: &Scope) -> Id {
        match s {
            Sexp::Sym(x) if x == "⊤" => self.push(if neg { Node::False } else { Node::True }),
            Sexp::Sym(x) if x == "⊥" => self.push(if neg { Node::True } else { Node::False }),
            Sexp::Sym(name) => {
                if let Some(e) = scope.boolean.get(name).cloned() {
                    self.build_bool(&e, neg, scope)
                } else {
                    // bare boolean variable / term
                    let t = self.build_term(s, scope);
                    self.push(Node::BoolTerm(neg, t))
                }
            }
            Sexp::List(items) => self.build_bool_list(items, neg, scope),
            _ => panic!("non-boolean in formula position: {s}"),
        }
    }

    fn build_bool_list(&mut self, items: &[Sexp], neg: bool, scope: &Scope) -> Id {
        match items[0].as_sym() {
            Some("let") => {
                let (inner, _) = self.with_lets(items, scope);
                self.build_bool(&items[2], neg, &inner)
            }
            Some("¬") => self.build_bool(&items[1], !neg, scope),
            Some("∧") => {
                // effective connective: ∧ when not negated, ∨ when negated (De Morgan)
                let kids = self.build_junction(&items[1..], neg, scope);
                self.junction(!neg, kids)
            }
            Some("∨") => {
                let kids = self.build_junction(&items[1..], neg, scope);
                self.junction(neg, kids)
            }
            Some(h) if Atom::from_head(h).is_some() => {
                let kind = Atom::from_head(h).unwrap();
                let a = self.build_term(&items[1], scope);
                let b = self.build_term(&items[2], scope);
                self.push(Node::Pred(kind, neg, a, b))
            }
            _ => {
                // a boolean-valued term (e.g. (fp.isNormal x))
                let t = self.build_term(&Sexp::List(items.to_vec()), scope);
                self.push(Node::BoolTerm(neg, t))
            }
        }
    }

    fn build_junction(&mut self, args: &[Sexp], neg: bool, scope: &Scope) -> Vec<Id> {
        args.iter().map(|a| self.build_bool(a, neg, scope)).collect()
    }

    /// Build an `∧` (and_kind=true) or `∨` (and_kind=false) node, flattening and
    /// applying ⊤/⊥ simplification — `and_kind` is the *effective* connective
    /// after negation has been pushed in.
    fn junction(&mut self, and_kind: bool, children: Vec<Id>) -> Id {
        let mut flat: Vec<Id> = Vec::new();
        for c in children {
            match &self.nodes[c as usize] {
                Node::True if and_kind => continue,      // identity
                Node::False if !and_kind => continue,    // identity
                Node::True if !and_kind => return self.push(Node::True), // annihilator of ∨
                Node::False if and_kind => return self.push(Node::False), // annihilator of ∧
                Node::And(gs) if and_kind => flat.extend(gs.clone()),     // unnest
                Node::Or(gs) if !and_kind => flat.extend(gs.clone()),     // unnest
                _ => flat.push(c),
            }
        }
        if flat.len() == 1 {
            return flat[0];
        }
        if and_kind {
            self.push(Node::And(flat))
        } else {
            self.push(Node::Or(flat))
        }
    }
}

/// Constant folds for term lists (z3 emits these literal forms).
fn fold_const(items: &[Sexp]) -> Option<Value> {
    // (_ bvN w)
    if items.len() == 3 && items[0].is_sym("_") {
        if let Some(name) = items[1].as_sym() {
            if let Some(w) = items[2].as_u32() {
                if let Some(rest) = name.strip_prefix("bv") {
                    let n = Integer::from_str_radix(rest, 10).expect("bv numeral");
                    return Some(Value::BV(BitVec::new(w, n)));
                }
            }
        }
    }
    // (fp (_ s 1) (_ e ew) (_ sig sw))
    if items.len() == 4 && items[0].is_sym("fp") {
        if let (Sexp::List(sgn), Sexp::List(exp), Sexp::List(sig)) =
            (&items[1], &items[2], &items[3])
        {
            if is_bvconst(sgn) && is_bvconst(exp) && is_bvconst(sig) {
                let ew = exp[2].as_u32().unwrap();
                let sw = sig[2].as_u32().unwrap();
                let sv = bvval(&sgn[1]);
                let ev = bvval(&exp[1]);
                let gv = bvval(&sig[1]);
                let value = (sv << (ew + sw)) + (ev << sw) + gv;
                return Some(Value::FP(FloatingPoint::from_bitvec(
                    &BitVec::new(sw + 1 + ew, value),
                    ew,
                    sw + 1,
                )));
            }
        }
    }
    // (_ +zero ew sw) and friends
    if items.len() == 4 && items[0].is_sym("_") {
        if let (Some(tag), Some(ew), Some(sw)) =
            (items[1].as_sym(), items[2].as_u32(), items[3].as_u32())
        {
            let f = |v: f64| Some(Value::FP(FloatingPoint::real_from_f64(v, ew, sw)));
            return match tag {
                "+zero" => f(0.0),
                "-zero" => f(-0.0),
                "+oo" => f(f64::INFINITY),
                "-oo" => f(f64::NEG_INFINITY),
                "NaN" => f(f64::NAN),
                _ => None,
            };
        }
    }
    // ((_ to_fp e s) (_ bvN w))
    if items.len() == 2 {
        if let (Sexp::List(h), Sexp::List(g)) = (&items[0], &items[1]) {
            if h.len() == 4
                && h[0].is_sym("_")
                && h[1].is_sym("to_fp")
                && g.len() == 3
                && g[0].is_sym("_")
                && g[1].as_sym().is_some_and(|s| s.starts_with("bv"))
            {
                let e = h[2].as_u32().unwrap();
                let s = h[3].as_u32().unwrap();
                let w = g[2].as_u32().unwrap();
                let v = bvval(&g[1]);
                return Some(Value::FP(FloatingPoint::from_bitvec(&BitVec::new(w, v), e, s)));
            }
        }
    }
    None
}

fn is_bvconst(items: &[Sexp]) -> bool {
    items.len() == 3
        && items[0].is_sym("_")
        && items[1].as_sym().is_some_and(|s| s.starts_with("bv"))
}
fn bvval(s: &Sexp) -> Integer {
    Integer::from_str_radix(&s.as_sym().unwrap()[2..], 10).expect("bv numeral")
}

/// Does `s` denote a boolean expression (for `let` classification)? Mirrors
/// `transform::boolean_expr`, but also resolves boolean let-vars in scope.
fn is_boolean(s: &Sexp, scope: &Scope) -> bool {
    match s {
        Sexp::Sym(x) => x == "⊤" || x == "⊥" || scope.boolean.contains_key(x),
        Sexp::List(items) => match items[0].as_sym() {
            Some(op) => {
                matches!(op, "¬" | "∧" | "∨" | "let") && (op != "let")
                    || Atom::from_head(op).is_some()
                    || (op == "let" && {
                        // a let whose body is boolean
                        items.len() == 3 && is_boolean(&items[2], scope)
                    })
            }
            None => false,
        },
        _ => false,
    }
}

fn rm(s: &Sexp) -> Round {
    s.as_sym()
        .and_then(rounding_mode)
        .unwrap_or_else(|| panic!("non-constant rounding mode: {s}"))
}

impl Dag {
    /// Build the DAG from the prepared boolean formula (a conjunction of asserts,
    /// in the core connective vocabulary `∧/∨/¬` with surface ops already mapped
    /// by `transform_expr`) and the variable declarations.
    pub fn build(formula: &Sexp, var_info: &HashMap<String, Type>) -> Dag {
        let mut b = Builder {
            nodes: Vec::new(),
            intern: HashMap::new(),
            vars: Vec::new(),
            var_idx: HashMap::new(),
        };
        // Pre-register declared variables in a deterministic order so var indices
        // are stable regardless of where each first appears in the formula.
        let mut names: Vec<&String> = var_info.keys().collect();
        names.sort();
        for name in names {
            b.var(name);
        }
        let scope = Scope::default();
        // Build the whole formula, then expose the flattened top-level conjuncts
        // as the asserts — matching `get_assertions` on the unnested formula
        // (the SLS scores and selects per-assert, so the granularity must agree).
        let root = b.build_bool(formula, false, &scope);
        let roots: Vec<Id> = match &b.nodes[root as usize] {
            Node::And(ch) => ch.clone(),
            _ => vec![root],
        };
        let mut dag = Dag {
            nodes: b.nodes,
            roots,
            vars: b.vars,
            assert_vars: Vec::new(),
            var_nodes: Vec::new(),
            live: Vec::new(),
            parents: Vec::new(),
            asserts_at: Vec::new(),
            node_vars: Vec::new(),
        };
        dag.assert_vars = dag.compute_assert_vars();
        dag.link_nodes();
        dag
    }

    /// Fill in the tables that moves use to find the nodes they affect.
    fn link_nodes(&mut self) {
        let n = self.nodes.len();
        self.var_nodes = vec![0; self.vars.len()];
        self.live = vec![false; n];
        self.parents = vec![Vec::new(); n];
        self.asserts_at = vec![Vec::new(); n];
        for (i, &root) in self.roots.iter().enumerate() {
            self.live[root as usize] = true;
            self.asserts_at[root as usize].push(i as u32);
        }
        for node in &self.nodes {
            let mut vars = vec![0; self.vars.len().div_ceil(64)];
            if let Node::Var(v) = node {
                vars[*v as usize / 64] |= 1 << (v % 64);
            }
            node.for_each_child(|k| {
                for (all, of_child) in vars.iter_mut().zip(&self.node_vars[k as usize]) {
                    *all |= of_child;
                }
            });
            self.node_vars.push(vars);
        }
        // Children have lower ids, so every parent is visited before its children.
        for (id, node) in self.nodes.iter().enumerate().rev() {
            if let Node::Var(v) = node {
                self.var_nodes[*v as usize] = id as Id;
            }
            if self.live[id] {
                node.for_each_child(|k| {
                    self.live[k as usize] = true;
                    if self.parents[k as usize].last() != Some(&(id as Id)) {
                        self.parents[k as usize].push(id as Id);
                    }
                });
            }
        }
    }

    /// For each assert (root), the sorted var indices in its cone.
    fn compute_assert_vars(&self) -> Vec<Vec<u32>> {
        let mut seen = vec![false; self.nodes.len()];
        let mut visited: Vec<Id> = Vec::new();
        self.roots
            .iter()
            .map(|&r| {
                let mut vars = Vec::new();
                let mut stack = vec![r];
                visited.clear();
                while let Some(id) = stack.pop() {
                    if seen[id as usize] {
                        continue;
                    }
                    seen[id as usize] = true;
                    visited.push(id);
                    match &self.nodes[id as usize] {
                        Node::Var(idx) => vars.push(*idx),
                        Node::Const(_) | Node::True | Node::False => {}
                        Node::Term(_, ch) | Node::And(ch) | Node::Or(ch) => stack.extend(ch),
                        Node::Pred(_, _, a, b) => {
                            stack.push(*a);
                            stack.push(*b);
                        }
                        Node::Ite(c, a, b) => {
                            stack.push(*c);
                            stack.push(*a);
                            stack.push(*b);
                        }
                        Node::BoolTerm(_, t) => stack.push(*t),
                    }
                }
                // reset `seen` for the nodes this assert visited, so the next
                // assert re-traverses shared subterms (otherwise it misses vars).
                for &v in &visited {
                    seen[v as usize] = false;
                }
                vars.sort_unstable();
                vars.dedup();
                vars
            })
            .collect()
    }

    pub fn num_nodes(&self) -> usize {
        self.nodes.len()
    }
    pub fn vars(&self) -> &[String] {
        &self.vars
    }
    pub fn num_asserts(&self) -> usize {
        self.roots.len()
    }

    /// Evaluate every node under `asn`, bottom-up.
    ///
    /// With `S = f64` only the boolean structure (`∧`-mean / `∨`-max, where
    /// rational denominators blow up) is approximate; values and atom distances
    /// stay exact. An all-ones result must then be confirmed with `Rational`.
    pub fn scorer<S: ScoreNum>(&self, c: &S, asn: &Assignment) -> Scorer<S> {
        let mut s = Scorer {
            val: vec![None; self.nodes.len()],
            scr: vec![None; self.nodes.len()],
            scores: Vec::new(),
            dirty: vec![0; self.nodes.len().div_ceil(64)],
            undo_val: Vec::new(),
            undo_scr: Vec::new(),
            undo_scores: Vec::new(),
        };
        self.reset(c, asn, &mut s);
        s
    }

    /// Re-evaluate every node under a new assignment.
    pub fn reset<S: ScoreNum>(&self, c: &S, asn: &Assignment, s: &mut Scorer<S>) {
        for (id, node) in self.nodes.iter().enumerate() {
            match node {
                Node::Const(_) if s.val[id].is_some() => {}
                Node::Var(idx) => {
                    let name = &self.vars[*idx as usize];
                    s.val[id] = Some(asn.get(name).expect("var in assignment").clone());
                }
                _ if !self.live[id] => {}
                _ if node.is_term() => s.val[id] = Some(self.node_value(id, &s.val, &s.scr)),
                _ => s.scr[id] = Some(self.node_score(id, c, &s.val, &s.scr)),
            }
        }
        s.scores.clear();
        s.scores.extend(self.roots.iter().map(|&r| s.scr[r as usize].clone().expect("root scored")));
    }

    /// Call `f` on the state after `var := value`, then restore `s`.
    pub fn try_move<S: ScoreNum, T>(
        &self,
        c: &S,
        var: VarId,
        value: &Value,
        s: &mut Scorer<S>,
        f: impl FnOnce(&Scorer<S>) -> T,
    ) -> T {
        self.make_move(c, var, value, s);
        let result = f(s);
        for (id, old) in s.undo_val.drain(..) {
            s.val[id as usize] = old;
        }
        for (id, old) in s.undo_scr.drain(..) {
            s.scr[id as usize] = old;
        }
        for (i, old) in s.undo_scores.drain(..) {
            s.scores[i] = old;
        }
        result
    }

    /// Set `var := value` in `s`, recomputing only what changes.
    pub fn make_move<S: ScoreNum>(&self, c: &S, var: VarId, value: &Value, s: &mut Scorer<S>) {
        s.undo_val.clear();
        s.undo_scr.clear();
        s.undo_scores.clear();
        let var_node = self.var_nodes[var as usize];
        if s.val[var_node as usize].as_ref() == Some(value) {
            return;
        }
        s.undo_val.push((var_node, s.val[var_node as usize].replace(value.clone())));
        self.mark_parents(var_node, &mut s.dirty);
        // Parents have higher ids, so one pass in id order recomputes each node
        // after everything it depends on.
        let mut word = var_node as usize / 64;
        while word < s.dirty.len() {
            if s.dirty[word] == 0 {
                word += 1;
                continue;
            }
            let i = word * 64 + s.dirty[word].trailing_zeros() as usize;
            s.dirty[word] &= s.dirty[word] - 1;
            let id = i as Id;
            if self.nodes[i].is_term() {
                let new = Some(self.node_value(i, &s.val, &s.scr));
                if new == s.val[i] {
                    continue;
                }
                s.undo_val.push((id, std::mem::replace(&mut s.val[i], new)));
            } else {
                let new = self.node_score(i, c, &s.val, &s.scr);
                if Some(&new) == s.scr[i].as_ref() {
                    continue;
                }
                for &a in &self.asserts_at[i] {
                    let old = std::mem::replace(&mut s.scores[a as usize], new.clone());
                    s.undo_scores.push((a as usize, old));
                }
                s.undo_scr.push((id, s.scr[i].replace(new)));
            }
            self.mark_parents(id, &mut s.dirty);
        }
    }

    fn mark_parents(&self, id: Id, dirty: &mut [u64]) {
        for &p in &self.parents[id as usize] {
            dirty[p as usize / 64] |= 1 << (p % 64);
        }
    }

    /// Per-assert scores under `asn` (convenience; evaluates from scratch).
    pub fn assert_scores(&self, c: &Rational, asn: &Assignment) -> Vec<Rational> {
        self.scorer(c, asn).scores
    }

    /// Whether node `id` depends on `var`.
    fn uses(&self, id: Id, var: VarId) -> bool {
        self.node_vars[id as usize][var as usize / 64] >> (var % 64) & 1 == 1
    }

    /// Values for `var` that should satisfy assert `i` while the other variables
    /// keep theirs, found by inverting the operations from an unsatisfied FP
    /// comparison down to `var`. Each operation is inverted as if it were exact, and
    /// the two neighbors of the result make up for rounding: for one operation, if
    /// `x op s = t` has a solution, then the exact inverse rounded up or down is one,
    /// except in trivial cases (Brain et al., CAV 2019). `var` occurring more than once
    /// also makes the result approximate. Empty if some operation on the way has no
    /// inverse.
    pub fn solve_for<S: ScoreNum>(
        &self,
        i: usize,
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Vec<Value> {
        let Some(solution) = self.solve_atom(i, var, s, rng).filter(|v| !v.is_nan()) else {
            return Vec::new();
        };
        [0, 1, -1].into_iter().map(|n| Value::FP(solution.step(n))).collect()
    }

    fn solve_atom<S: ScoreNum>(
        &self,
        i: usize,
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Option<FloatingPoint> {
        let (side, bound, direction, gap) = self.violated_atom(i, var, s, rng)?;
        self.invert(side, bound.step(direction * gap), var, s, rng)
    }

    /// An unsatisfied FP comparison in assert `i` that depends on `var`: the side to move,
    /// the value of the other side, and where the side must lie: below (-1), at (0) or above
    /// (1) that value, and by how many floats.
    fn violated_atom<'s, S: ScoreNum>(
        &self,
        i: usize,
        var: VarId,
        s: &'s Scorer<S>,
        rng: &mut Rng,
    ) -> Option<(Id, &'s FloatingPoint, i64, i64)> {
        let mut id = self.roots[i];
        while let Node::And(ch) | Node::Or(ch) = &self.nodes[id as usize] {
            let unsatisfied = |k: Id| s.scr[k as usize].as_ref().is_some_and(|x| *x < S::one());
            let open: Vec<Id> =
                ch.iter().copied().filter(|&k| self.uses(k, var) && unsatisfied(k)).collect();
            if open.is_empty() {
                return None;
            }
            id = open[rng.below(open.len())];
        }
        let Node::Pred(kind, neg, a, b) = &self.nodes[id as usize] else {
            return None;
        };
        // Move the side that depends on `var` relative to the other one.
        let move_left = match (self.uses(*a, var), self.uses(*b, var)) {
            (true, true) => rng.coin_flip(0.5),
            (left, _) => left,
        };
        let (side, other) = if move_left { (*a, *b) } else { (*b, *a) };
        let Some(Value::FP(bound)) = &s.val[other as usize] else {
            return None;
        };
        if bound.is_nan() {
            return None;
        }
        // Where `a` must lie: below (-1), at (0) or above (1) `b`, and by how many floats.
        let (direction, gap) = match (kind, neg) {
            (Atom::FpLt, false) | (Atom::FpGeq, true) => (-1, 1),
            (Atom::FpLeq, false) | (Atom::FpGt, true) => (-1, 0),
            (Atom::FpGt, false) | (Atom::FpLeq, true) => (1, 1),
            (Atom::FpGeq, false) | (Atom::FpLt, true) => (1, 0),
            (Atom::FpEq | Atom::Eq, false) => (0, 0),
            (Atom::FpEq | Atom::Eq, true) => (if rng.coin_flip(0.5) { 1 } else { -1 }, 1),
            (Atom::BvUlt, _) => return None,
        };
        Some((side, bound, if move_left { direction } else { -direction }, gap))
    }

    /// A value for `var` that should give node `id` the value `target`.
    fn invert<S: ScoreNum>(
        &self,
        mut id: Id,
        mut target: FloatingPoint,
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Option<FloatingPoint> {
        const RNE: Round = Round::Nearest;
        let value = |id: Id| s.val[id as usize].as_ref().expect("child value");
        loop {
            if target.is_nan() {
                return None;
            }
            let Some((op, ch, k)) = self.operand(&mut id, var, s, rng)? else {
                return Some(target);
            };
            let Value::FP(old) = value(ch[k]) else {
                return None;
            };
            // The other operand, or `old` itself for a unary operation.
            let other = value(ch[ch.len() - 1 - k]).as_fp();
            let (x, first) = (&target, k == 0);
            target = match op {
                // `x - x` and `x / x` do not depend on `x` (NaN aside)
                Op::FpSub(_) | Op::FpDiv(_) if ch[0] == ch[1] => return None,
                Op::FpAdd(_) if ch[0] == ch[1] => {
                    x.fpdiv(&FloatingPoint::real_from_f64(2.0, x.exp_width, x.sig_width), RNE)
                }
                Op::FpMul(_) if ch[0] == ch[1] => {
                    let root = x.fpsqrt(RNE);
                    if old.is_negative() { root.fpneg() } else { root }
                }
                Op::FpAdd(_) => x.fpsub(other, RNE),
                Op::FpSub(_) if first => x.fpadd(other, RNE),
                Op::FpSub(_) => other.fpsub(x, RNE),
                Op::FpMul(_) => x.fpdiv(other, RNE),
                Op::FpDiv(_) if first => x.fpmul(other, RNE),
                Op::FpDiv(_) => other.fpdiv(x, RNE),
                Op::FpSqrt(_) if !x.is_negative() => x.fpmul(x, RNE),
                Op::FpNeg => x.fpneg(),
                Op::FpAbs if !x.is_negative() => {
                    if old.is_negative() { x.fpneg() } else { x.clone() }
                }
                Op::ToFp(..) => x.fpconv(old.exp_width, old.sig_width, RNE),
                _ => return None,
            };
            id = ch[k];
        }
    }

    /// One step down from term `id` towards `var`: the operation, its operands, and the
    /// index of the one to follow. `Some(None)` if `id` is `var` itself. Skips over `ite`s by
    /// setting `id` to the branch they take.
    #[allow(clippy::type_complexity)]
    fn operand<S: ScoreNum>(
        &self,
        id: &mut Id,
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Option<Option<(Op, &[Id], usize)>> {
        loop {
            match &self.nodes[*id as usize] {
                Node::Var(_) => return Some(None),
                Node::Ite(cond, a, b) => {
                    // as in `node_value`, the condition holds iff its score is one
                    *id = if s.scr[*cond as usize] == Some(S::one()) { *a } else { *b };
                    if !self.uses(*id, var) {
                        return None;
                    }
                }
                Node::Term(op, ch) => {
                    let k = match ch[..] {
                        [a, b] if self.uses(a, var) && self.uses(b, var) => rng.below(2),
                        [a, _] if !self.uses(a, var) => 1,
                        _ => 0,
                    };
                    return Some(Some((*op, ch, k)));
                }
                _ => return None,
            }
        }
    }

    /// Like [`Dag::solve_for`], but inverts each operation with its rounding, and for all
    /// values that satisfy the comparison instead of one. Every operation is monotone in
    /// each operand (`x / y` and `x * x` on either side of zero), so the operands that give
    /// a range of results are a range again, which bisection over the floats finds
    /// ([`preimage`]). If no operand reaches the results, the search goes on with the two
    /// neighboring floats between which the operation jumps over them. The result is
    /// approximate if `var` occurs more than once, and it does not tell the two zeros apart,
    /// which `=` does.
    ///
    /// Returns the end of the final range that is nearest to the current value, a random
    /// value inside, and the other end.
    pub fn solve_range<S: ScoreNum>(
        &self,
        i: usize,
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Vec<Value> {
        let Some((lo, hi)) = self.violated_atom(i, var, s, rng).and_then(|atom| {
            let (side, bound, direction, gap) = atom;
            let (at, gap, inf) = (bound.position()?, i128::from(gap), infinity(bound)?);
            let range = match direction {
                0 => (at, at),
                1 => (at + gap, inf),
                _ => (-inf, at - gap),
            };
            // `x > oo` has no solution
            (range.0 <= range.1).then(|| self.invert_range(side, range, var, s, rng))?
        }) else {
            return Vec::new();
        };
        let Value::FP(old) = self.var_value(var, s) else {
            return Vec::new();
        };
        let (near, far) = match old.position() {
            Some(p) if p > midpoint(lo, hi) => (hi, lo),
            _ => (lo, hi),
        };
        let inside = lo + ((hi as f64 - lo as f64) * rng.unit()) as i128;
        let mut positions = vec![near, inside.clamp(lo, hi), far];
        positions.dedup();
        let value = |p| Value::FP(FloatingPoint::at_position(p, old.exp_width, old.sig_width));
        positions.into_iter().map(value).collect()
    }

    /// The range of `var` that gives node `id` a value in `target`. Ranges are pairs of
    /// [positions](FloatingPoint::position), both ends included.
    fn invert_range<S: ScoreNum>(
        &self,
        mut id: Id,
        mut target: (i128, i128),
        var: VarId,
        s: &Scorer<S>,
        rng: &mut Rng,
    ) -> Option<(i128, i128)> {
        let value = |id: Id| s.val[id as usize].as_ref().expect("child value");
        loop {
            let Some((op, ch, k)) = self.operand(&mut id, var, s, rng)? else {
                return Some(target);
            };
            let Value::FP(old) = value(ch[k]) else {
                return None;
            };
            let inf = infinity(old)?;
            let (all, below, above) = ((-inf, inf), (-inf, -1), (0, inf));
            let square = ch.len() == 2 && ch[0] == ch[1];
            // The other operand, unless there is none.
            let other = if ch.len() == 1 || square { None } else { Some(value(ch[1 - k]).as_fp()) };
            if other.is_some_and(|y| y.is_nan() || y.is_infinity()) {
                return None;
            }
            let first = k == 0;
            let up = other.is_none_or(|y| !y.is_negative());
            // Where the operation is monotone in the operand, and whether it increases there.
            let pieces = match op {
                // `x - x` and `x / x` do not depend on `x` (NaN aside)
                Op::FpSub(_) | Op::FpDiv(_) if square => return None,
                Op::FpMul(_) | Op::FpDiv(_) if other.is_some_and(|y| y.is_zero()) => return None,
                Op::FpAdd(_) | Op::ToFp(..) => vec![(all, true)],
                Op::FpSub(_) => vec![(all, first)],
                Op::FpNeg => vec![(all, false)],
                Op::FpMul(_) if !square => vec![(all, up)],
                Op::FpDiv(_) if first => vec![(all, up)],
                Op::FpDiv(_) => vec![(below, !up), (above, !up)],
                Op::FpMul(_) | Op::FpAbs => vec![(below, false), (above, true)],
                Op::FpSqrt(_) => vec![(above, true)],
                _ => return None,
            };
            let result = |position: i128| {
                let x = &FloatingPoint::at_position(position, old.exp_width, old.sig_width);
                let y = other.unwrap_or(x);
                let (a, b) = if first { (x, y) } else { (y, x) };
                let result = match op {
                    Op::FpAdd(r) => a.fpadd(b, r.round()),
                    Op::FpSub(r) => a.fpsub(b, r.round()),
                    Op::FpMul(r) => a.fpmul(b, r.round()),
                    Op::FpDiv(r) => a.fpdiv(b, r.round()),
                    Op::FpSqrt(r) => x.fpsqrt(r.round()),
                    Op::FpNeg => x.fpneg(),
                    Op::FpAbs => x.fpabs(),
                    Op::ToFp(r, e, s) => x.fpconv(e, s, r.round()),
                    _ => unreachable!("handled above"),
                };
                result.position().expect("no NaN for these operands")
            };
            // The piece of the current value if it reaches the target, or else another one.
            let position = old.position();
            let current = pieces.iter().position(|&((lo, hi), _)| {
                position.is_some_and(|p| lo <= p && p <= hi)
            });
            let current = current.unwrap_or_else(|| rng.below(pieces.len()));
            let solve = |&(domain, up): &((i128, i128), bool)| preimage(domain, up, target, result);
            target = solve(&pieces[current]).or_else(|jump| {
                pieces.iter().find_map(|piece| solve(piece).ok()).ok_or(jump)
            }).unwrap_or_else(|jump| jump);
            id = ch[k];
        }
    }

    /// The variables that assert `i` depends on.
    pub fn assert_vars(&self, i: usize) -> &[VarId] {
        &self.assert_vars[i]
    }

    pub fn var_name(&self, var: VarId) -> &str {
        &self.vars[var as usize]
    }

    /// The value of `var` in `s`.
    pub fn var_value<'s, S>(&self, var: VarId, s: &'s Scorer<S>) -> &'s Value {
        s.val[self.var_nodes[var as usize] as usize].as_ref().expect("variable has a value")
    }

    /// `(assert (= const var))` for every variable reachable in the formula,
    /// matching `sls::get_models`.
    pub fn models(&self, asn: &Assignment) -> Vec<Sexp> {
        let mut idxs: Vec<u32> = self.assert_vars.iter().flatten().copied().collect();
        idxs.sort_unstable();
        idxs.dedup();
        let mut names: Vec<&String> = idxs.iter().map(|&i| &self.vars[i as usize]).collect();
        names.sort();
        names
            .into_iter()
            .map(|name| {
                let cst = match asn.get(name).expect("model var") {
                    Value::BV(b) => b.to_bv_const(),
                    Value::FP(f) => f.to_fp_const(),
                };
                Sexp::List(vec![
                    Sexp::sym("assert"),
                    Sexp::List(vec![Sexp::sym("="), cst, Sexp::sym(name.clone())]),
                ])
            })
            .collect()
    }

    /// The value of term node `id`, given its children's values.
    fn node_value<S: ScoreNum>(&self, id: usize, val: &[Option<Value>], scr: &[Option<S>]) -> Value {
        match &self.nodes[id] {
            Node::Const(x) => x.clone(),
            Node::Term(op, ch) => self.apply_op(*op, ch, val),
            Node::Ite(cond, a, b) => {
                // the boolean condition is true iff its score is exactly 1
                // (satisfied atoms score exactly one(), preserved by ∧-mean/∨-max
                // in both Rational and f64), so this select is exact.
                let taken = if scr[*cond as usize] == Some(S::one()) { *a } else { *b };
                val[taken as usize].clone().expect("child value")
            }
            _ => unreachable!("not a computed term node"),
        }
    }

    /// The score of boolean node `id`, given its children's values and scores.
    /// Generic over the score type `S` ([`Rational`] for the exact path, `f64`
    /// for `--f64-score`): term values are exact either way; only the
    /// boolean-structure aggregation (`∧`-mean / `∨`-max) runs in `S`.
    fn node_score<S: ScoreNum>(&self, id: usize, c: &S, val: &[Option<Value>], scr: &[Option<S>]) -> S {
        let v = |i: Id| val[i as usize].as_ref().expect("child value");
        match &self.nodes[id] {
            Node::True => S::one(),
            Node::False => S::zero(),
            Node::And(ch) if ch.is_empty() => S::one(),
            Node::And(ch) => {
                let mut sum = S::zero();
                for &k in ch {
                    sum = sum + scr[k as usize].clone().expect("and child");
                }
                sum / S::from_count(ch.len())
            }
            Node::Or(ch) => {
                let mut m = S::zero();
                for &k in ch {
                    let s = scr[k as usize].as_ref().expect("or child");
                    if *s > m {
                        m = s.clone();
                    }
                }
                m
            }
            Node::Pred(kind, neg, a, b) => score_atom(c, kind.head(), *neg, v(*a), v(*b)),
            Node::BoolTerm(neg, t) => score_bool_value(*neg, v(*t)),
            _ => unreachable!("not a boolean node"),
        }
    }

    fn apply_op(&self, op: Op, ch: &[Id], val: &[Option<Value>]) -> Value {
        let bv = |i: usize| val[ch[i] as usize].as_ref().unwrap().as_bv();
        let fp = |i: usize| val[ch[i] as usize].as_ref().unwrap().as_fp();
        match op {
            Op::BvNeg => Value::BV(bv(0).bvneg()),
            Op::BvAdd => Value::BV(bv(0).bvadd(bv(1))),
            Op::BvSub => Value::BV(bv(0).bvsub(bv(1))),
            Op::BvMul => Value::BV(bv(0).bvmul(bv(1))),
            Op::BvUdiv => Value::BV(bv(0).bvudiv(bv(1))),
            Op::BvUrem => Value::BV(bv(0).bvurem(bv(1))),
            Op::BvNot => Value::BV(bv(0).bvnot()),
            Op::BvAnd => Value::BV(bv(0).bvand(bv(1))),
            Op::BvOr => Value::BV(bv(0).bvor(bv(1))),
            Op::FpNeg => Value::FP(fp(0).fpneg()),
            Op::FpAbs => Value::FP(fp(0).fpabs()),
            Op::FpAdd(r) => Value::FP(fp(0).fpadd(fp(1), r.round())),
            Op::FpSub(r) => Value::FP(fp(0).fpsub(fp(1), r.round())),
            Op::FpMul(r) => Value::FP(fp(0).fpmul(fp(1), r.round())),
            Op::FpDiv(r) => Value::FP(fp(0).fpdiv(fp(1), r.round())),
            Op::FpSqrt(r) => Value::FP(fp(0).fpsqrt(r.round())),
            Op::FpIsNormal => Value::BV(BitVec::from_bool(fp(0).is_normal())),
            Op::FpIsSubnormal => Value::BV(BitVec::from_bool(fp(0).is_subnormal())),
            Op::FpIsZero => Value::BV(BitVec::from_bool(fp(0).is_zero())),
            Op::FpIsPositive => Value::BV(BitVec::from_bool(fp(0).is_positive())),
            Op::FpIsNaN => Value::BV(BitVec::from_bool(fp(0).is_nan())),
            Op::FpIsInfinite => Value::BV(BitVec::from_bool(fp(0).is_infinity())),
            Op::ToFp(r, e, s) => Value::FP(fp(0).fpconv(e, s, r.round())),
        }
    }
}

/// The position of infinity in the format of `x`.
fn infinity(x: &FloatingPoint) -> Option<i128> {
    FloatingPoint::plus_inf(x.exp_width, x.sig_width).position()
}

/// Halfway between two positions, rounded down. Their difference can overflow.
fn midpoint(lo: i128, hi: i128) -> i128 {
    (lo >> 1) + (hi >> 1) + (lo & hi & 1)
}

/// The positions in `domain` where the monotone `f` lies in `target`. If there are none, the
/// two neighbors between which `f` jumps over the target, or the end of the domain that
/// comes nearest to it, as an error.
fn preimage(
    domain: (i128, i128),
    increasing: bool,
    target: (i128, i128),
    f: impl Fn(i128) -> i128,
) -> Result<(i128, i128), (i128, i128)> {
    // The first position in the domain where `holds`, or the one after its end.
    let first = |holds: &dyn Fn(i128) -> bool| {
        let (mut lo, mut hi) = (domain.0, domain.1 + 1);
        while lo < hi {
            let mid = midpoint(lo, hi);
            if holds(f(mid)) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };
    let (start, end) = if increasing {
        (first(&|y| y >= target.0), first(&|y| y > target.1) - 1)
    } else {
        (first(&|y| y <= target.1), first(&|y| y < target.0) - 1)
    };
    if start <= end {
        Ok((start, end))
    } else {
        Err((end.max(domain.0), start.min(domain.1)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parsing::parse::{get_assertions, get_formula, get_var_info, prepare_formula};
    use crate::parsing::reader::read_all;
    use crate::score::score;
    use crate::sls::randomize_assignment;

    // Reference scores: the recursive `score()` on the fully-prepared formula —
    // exactly what the SLS uses today.
    fn check_against(dag_source: &Sexp, smt: &str, seed: u64) {
        let cmds = read_all(smt);
        let var_info = get_var_info(&cmds);
        let dag = Dag::build(dag_source, &var_info);
        let asserts = get_assertions(&prepare_formula(&cmds));
        let c = Rational::from((1, 2));
        let mut rng = Rng::from_seed(seed);
        for _ in 0..6 {
            let asn = randomize_assignment(&var_info, &mut rng);
            let dag_scores = dag.assert_scores(&c, &asn);
            let ref_scores: Vec<Rational> =
                asserts.iter().map(|a| score(&c, &asn, &[], a)).collect();
            assert_eq!(dag_scores, ref_scores, "DAG vs score() mismatch");
        }
    }

    // Build the DAG from the fully-prepared formula.
    fn check(smt: &str) {
        check_against(&prepare_formula(&read_all(smt)), smt, 7);
    }

    // Build the DAG from the *un-normalized* `get_formula` output (lets kept, not
    // NNF'd) — the integration path that lets us skip the OOM-prone passes.
    fn check_raw(smt: &str) {
        check_against(&get_formula(&read_all(smt)), smt, 11);
    }

    #[test]
    fn dag_from_raw_with_negation() {
        check_raw(
            "(declare-fun x () Float32)\n\
             (declare-fun y () Float32)\n\
             (assert (not (and (fp.lt x y) (fp.gt x y))))\n\
             (assert (or (fp.eq x y) (not (fp.leq x y))))\n\
             (assert (=> (fp.lt x y) (fp.leq x y)))\n\
             (check-sat)",
        );
    }

    #[test]
    fn dag_from_raw_with_let() {
        check_raw(
            "(declare-fun x () Float32)\n\
             (declare-fun y () Float32)\n\
             (assert (let ((s (fp.add roundNearestTiesToEven x y)))\n\
                       (let ((d (fp.sub roundTowardZero s x)))\n\
                         (fp.lt (fp.mul roundNearestTiesToEven s d) y))))\n\
             (check-sat)",
        );
    }

    #[test]
    fn dag_matches_score_fp() {
        check(
            "(declare-fun x () Float32)\n\
             (declare-fun y () Float32)\n\
             (assert (fp.lt (fp.add roundNearestTiesToEven x y) x))\n\
             (assert (fp.eq (fp.mul roundTowardZero x x) y))\n\
             (check-sat)",
        );
    }

    #[test]
    fn dag_matches_score_bv() {
        check(
            "(declare-fun a () (_ BitVec 8))\n\
             (declare-fun b () (_ BitVec 8))\n\
             (assert (bvult (bvadd a b) a))\n\
             (assert (= (bvand a b) b))\n\
             (check-sat)",
        );
    }

    #[test]
    fn dag_matches_score_fp_abs() {
        // fp.abs must agree between the DAG evaluator and the reference score()/eval
        check(
            "(declare-fun x () Float32)\n\
             (declare-fun y () Float32)\n\
             (assert (fp.lt (fp.abs (fp.sub roundNearestTiesToEven x y)) y))\n\
             (assert (fp.gt (fp.abs x) (fp.neg y)))\n\
             (check-sat)",
        );
    }

    /// Walk through random single-variable moves: `make_move` and `try_move` must
    /// agree with a full evaluation, and `try_move` must restore the state.
    fn check_moves<S: ScoreNum + std::fmt::Debug>(smt: &str) {
        let cmds = read_all(smt);
        let var_info = get_var_info(&cmds);
        let dag = Dag::build(&get_formula(&cmds), &var_info);
        let c = S::from_rational(&Rational::from((1, 2)));
        let mut rng = Rng::from_seed(3);
        let mut asn = randomize_assignment(&var_info, &mut rng);
        let mut state = dag.scorer(&c, &asn);
        for step in 0..300 {
            let id = rng.below(dag.vars.len()) as VarId;
            let var = dag.var_name(id);
            let value = match (&asn[var], step % 3) {
                (Value::FP(f), 0) => Value::FP(f.fpneg()),
                (Value::FP(f), 1) => {
                    let near = f.extended_neighbors(&mut rng);
                    Value::FP(near[rng.below(near.len())].clone())
                }
                _ => randomize_assignment(&var_info, &mut rng)[var].clone(),
            };
            let mut next = asn.clone();
            next.insert(var.to_string(), value.clone());
            let expected = dag.scorer(&c, &next).scores;
            let before = (state.val.clone(), state.scr.clone(), state.scores.clone());
            let tried = dag.try_move(&c, id, &value, &mut state, |s| s.scores().to_vec());
            assert_eq!(tried, expected, "try_move, step {step}");
            assert!(before == (state.val.clone(), state.scr.clone(), state.scores.clone()));
            if step % 2 == 0 {
                dag.make_move(&c, id, &value, &mut state);
                asn = next;
                assert_eq!(state.scores(), expected, "make_move, step {step}");
            }
            assert!(state.dirty.iter().all(|w| *w == 0));
        }
    }

    #[test]
    fn incremental_moves_match_full_evaluation() {
        let formulas = [
            "(declare-fun x () Float32) (declare-fun y () Float32) (declare-fun z () Float64)\n\
             (assert (or (fp.lt (fp.add RNE x y) x) (and (fp.leq x y) (not (fp.isNaN x)))))\n\
             (assert (fp.eq (fp.mul RTZ x x) y))\n\
             (assert (fp.leq ((_ to_fp 11 53) RNE x) (fp.div RNE z (fp.abs z))))\n\
             (assert (fp.lt x (fp.mul RNE x x)))",
            "(declare-fun x () Float32) (declare-fun y () Float32)\n\
             (assert (let ((s (fp.add RNE x y))) (let ((d (fp.sub RTZ s x)))\n\
               (fp.lt (fp.mul RNE s d) (ite (fp.lt x y) s (fp.neg y))))))\n\
             (assert (not (and (fp.lt x y) (fp.gt x y))))",
            "(declare-fun a () (_ BitVec 8)) (declare-fun b () (_ BitVec 8)) (declare-fun p () Bool)\n\
             (assert (or p (bvult (bvadd a b) a))) (assert (= (bvand a b) b))",
        ];
        for smt in formulas {
            check_moves::<Rational>(smt);
            check_moves::<f64>(smt);
        }
    }

    /// An `ite` must follow its condition even when neither branch changes: the first
    /// assert has to score like the second if the fourth holds, else like the third.
    /// (`get_formula` puts the last assert first.)
    #[test]
    fn ite_follows_its_condition() {
        let smt = "(declare-fun x () Float32) (declare-fun y () Float32)\n\
             (declare-fun z () Float32) (declare-fun w () Float32)\n\
             (assert (fp.lt (ite (fp.lt x y) z w) (fp.add RNE z w)))\n\
             (assert (fp.lt z (fp.add RNE z w)))\n\
             (assert (fp.lt w (fp.add RNE z w)))\n\
             (assert (fp.lt x y))";
        let cmds = read_all(smt);
        let dag = Dag::build(&get_formula(&cmds), &get_var_info(&cmds));
        let mut rng = Rng::from_seed(5);
        let small = |rng: &mut Rng| {
            Value::FP(FloatingPoint::real_from_f64(rng.below(9) as f64 - 4.0, 8, 24))
        };
        let asn = ["x", "y", "z", "w"].map(|v| (v.to_string(), small(&mut rng)));
        let mut state = dag.scorer(&0.5, &asn.into_iter().collect());
        let mut taken = [0, 0];
        for _ in 0..500 {
            dag.make_move(&0.5, rng.below(4) as VarId, &small(&mut rng), &mut state);
            let [condition, w, z, ite] = state.scores()[..] else { panic!("four asserts") };
            let holds = condition == 1.0;
            taken[usize::from(holds)] += 1;
            assert_eq!(ite, if holds { z } else { w });
        }
        assert!(taken.iter().all(|&n| n > 50), "both branches must be taken: {taken:?}");
    }

    /// The DAG of `(assert f)` over the variables x, y, z, of format `(e, s)`, and their ids.
    fn xyz_dag(f: &str, (e, s): (u32, u32)) -> (Dag, [VarId; 3]) {
        let decl = |v| format!("(declare-fun {v} () (_ FloatingPoint {e} {s}))");
        let cmds = read_all(&format!("{} {} {}\n(assert {f})", decl("x"), decl("y"), decl("z")));
        let dag = Dag::build(&get_formula(&cmds), &get_var_info(&cmds));
        let ids = ["x", "y", "z"].map(|v| (0..3).find(|&i| dag.var_name(i) == v).unwrap());
        (dag, ids)
    }

    fn xyz_state(dag: &Dag, values: [FloatingPoint; 3]) -> Scorer<f64> {
        let names = ["x", "y", "z"].map(String::from);
        dag.scorer(&0.5, &names.into_iter().zip(values.map(Value::FP)).collect())
    }

    fn satisfies(dag: &Dag, var: VarId, v: &Value, state: &mut Scorer<f64>) -> bool {
        dag.try_move(&0.5, var, v, state, |after| after.scores()[0] == 1.0)
    }

    const FORMATS: [(u32, u32); 4] = [(5, 11), (8, 24), (11, 53), (15, 113)];

    /// `solve_for` must nearly always satisfy an inequality whose operations it can invert.
    #[test]
    fn solve_for_satisfies_invertible_asserts() {
        let formulas = [
            "(fp.lt (fp.add RNE (fp.mul RNE x y) z) y)",
            "(fp.geq (fp.div RNE y (fp.sub RNE x z)) z)",
            "(not (fp.leq (fp.neg (fp.div RNE x z)) y))",
            "(fp.gt z (fp.sub RNE y (fp.add RNE x x)))",
            "(fp.leq (fp.abs x) (fp.abs (fp.add RNE y z)))",
            "(fp.gt (fp.sqrt RNE x) (fp.abs z))",
            "(fp.lt ((_ to_fp 11 53) RNE x) ((_ to_fp 11 53) RNE (fp.mul RNE y z)))",
            "(or (fp.lt x (fp.add RNE y z)) (and (fp.gt x z) (fp.gt x y)))",
            "(fp.lt (ite (fp.lt y z) (fp.add RNE x y) (fp.mul RNE x z)) y)",
        ];
        let mut rng = Rng::from_seed(11);
        for f in formulas {
            for (e, s) in FORMATS {
                let (dag, [x, ..]) = xyz_dag(f, (e, s));
                let (mut tried, mut solved) = (0, 0);
                while tried < 200 {
                    let mut state = xyz_state(&dag, [(); 3].map(|()| {
                        let value = f64::from(rng.below(2001) as u32) / 8.0 - 125.0;
                        FloatingPoint::real_from_f64(value, e, s)
                    }));
                    if state.scores()[0] == 1.0 {
                        continue;
                    }
                    tried += 1;
                    let values = dag.solve_for(0, x, &state, &mut rng);
                    solved += usize::from(values.iter().any(|v| satisfies(&dag, x, v, &mut state)));
                }
                println!("{solved}/{tried} ({e}, {s}) {f}");
                assert!(solved * 10 >= tried * 9, "only {solved} of {tried} solved in ({e}, {s}): {f}");
            }
        }
    }

    /// For one operation, `solve_for` must find a solution whenever there is one nearby.
    #[test]
    fn solve_for_is_complete_for_one_operation() {
        let mut rng = Rng::from_seed(12);
        for op in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
            for rm in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
                for operands in ["x y", "y x"] {
                    for (e, s) in FORMATS {
                        let (dag, [x, ..]) = xyz_dag(&format!("(fp.eq ({op} {rm} {operands}) z)"), (e, s));
                        for _ in 0..60 {
                            let [y, z] = [(); 2].map(|()| {
                                let f = FloatingPoint::from_bitvec(&BitVec::random(e + s, &mut rng), e, s);
                                if f.is_nan() { FloatingPoint::real_from_f64(1.5, e, s) } else { f }
                            });
                            let nan = FloatingPoint::nan(e, s);
                            let mut state = xyz_state(&dag, [nan, y, z]);
                            let values = dag.solve_for(0, x, &state, &mut rng);
                            let Some(Value::FP(middle)) = values.first() else { continue };
                            let mut exists = false;
                            for n in -20..=20 {
                                exists |= satisfies(&dag, x, &Value::FP(middle.step(n)), &mut state);
                            }
                            let found = values.iter().any(|v| satisfies(&dag, x, v, &mut state));
                            assert_eq!(found, exists, "{op} {rm} {operands} ({e}, {s})");
                        }
                    }
                }
            }
        }
    }

    /// For one operation, `solve_range` must return the whole range of solutions around its
    /// first value, and a solution whenever there is one. Checked against all values of a
    /// format with 7 bits.
    #[test]
    fn solve_range_is_exact_for_one_operation() {
        let (e, s) = (3, 4);
        let inf = infinity(&FloatingPoint::initialize(e, s)).unwrap();
        let mut rng = Rng::from_seed(15);
        let mut terms: Vec<String> = ["(fp.neg x)", "(fp.abs x)", "x"].map(String::from).to_vec();
        for rm in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
            for op in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
                terms.extend(["x y", "y x"].map(|operands| format!("({op} {rm} {operands})")));
            }
            terms.extend([format!("(fp.add {rm} x x)"), format!("(fp.mul {rm} x x)"), format!("(fp.sqrt {rm} x)")]);
        }
        let mut solved = 0;
        for term in terms {
            for atom in ["(fp.leq T z)", "(fp.lt z T)", "(fp.eq T z)", "(not (fp.lt T z))", "(not (fp.eq z T))"] {
                let (dag, [x, ..]) = xyz_dag(&atom.replace('T', &term), (e, s));
                for _ in 0..150 {
                    let position = |rng: &mut Rng| rng.below(2 * inf as usize + 1) as i128 - inf;
                    let value = |p| FloatingPoint::at_position(p, e, s);
                    let [old, y, z] = [(); 3].map(|()| value(position(&mut rng)));
                    let mut state = xyz_state(&dag, [old, y, z]);
                    if state.scores()[0] == 1.0 {
                        continue;
                    }
                    let holds: Vec<bool> = (-inf..=inf)
                        .map(|p| satisfies(&dag, x, &Value::FP(value(p)), &mut state))
                        .collect();
                    let positions: Vec<i128> = dag
                        .solve_range(0, x, &state, &mut rng)
                        .iter()
                        .map(|v| v.as_fp().position().unwrap())
                        .collect();
                    let (Some(lo), Some(hi)) = (positions.iter().min(), positions.iter().max()) else {
                        continue; // the result does not depend on `x`, or `z` is an infinity
                    };
                    let at = |p: i128| holds.get((p + inf) as usize).copied().unwrap_or(false);
                    let context = format!("{atom} {term} {positions:?} {holds:?}");
                    if atom != "(not (fp.eq z T))" {
                        assert_eq!(at(*lo), holds.contains(&true), "{context}");
                    }
                    if at(*lo) {
                        solved += 1;
                        assert!((*lo..=*hi).all(at), "{context}");
                        // zero separates the two pieces of `x / y`, `x * x` and `abs`
                        assert!(!at(lo - 1) || *lo == 0, "{context}");
                        assert!(!at(hi + 1) || *hi == -1, "{context}");
                    }
                }
            }
        }
        assert!(solved > 5_000, "only {solved} cases");
    }

    /// The solutions of `x + y = y` other than zero come from rounding.
    #[test]
    fn solve_range_uses_rounding() {
        let mut rng = Rng::from_seed(16);
        for (e, s) in [(8, 24), (11, 53), (15, 113)] {
            let (dag, [x, ..]) = xyz_dag("(= (fp.add RNE x y) y)", (e, s));
            let one = FloatingPoint::real_from_f64(1.0, e, s);
            let mut state = xyz_state(&dag, [one.clone(), one.clone(), one]);
            let values = dag.solve_range(0, x, &state, &mut rng);
            // the largest `x` that is rounded away
            let half_ulp = FloatingPoint::real_from_f64(0.5f64.powi(s as i32), e, s);
            assert_eq!(values[0], Value::FP(half_ulp));
            assert!(values.iter().all(|v| satisfies(&dag, x, v, &mut state)));
        }
    }

    /// Only the branch an `ite` takes can be solved, even if both have the same value.
    #[test]
    fn solve_for_follows_the_taken_branch() {
        let sixty_four = "(fp #b0 #b10000101 #b00000000000000000000000)";
        let mut rng = Rng::from_seed(13);
        let real = |v| FloatingPoint::real_from_f64(v, 8, 24);
        for branches in ["(fp.mul RNE x x) (fp.add RNE x x)", "(fp.add RNE x x) (fp.mul RNE x x)"] {
            for (y, z) in [(0.0, 1.0), (1.0, 0.0)] {
                let (dag, [x, ..]) =
                    xyz_dag(&format!("(fp.gt (ite (fp.lt y z) {branches}) {sixty_four})"), (8, 24));
                // both branches are 4
                let mut state = xyz_state(&dag, [real(2.0), real(y), real(z)]);
                let values = dag.solve_for(0, x, &state, &mut rng);
                assert!(values.iter().any(|v| satisfies(&dag, x, v, &mut state)), "{branches} {y} {z}");
            }
        }
        // `x` is not in the branch that is taken
        let (dag, [x, ..]) = xyz_dag("(fp.gt (ite (fp.lt y z) x y) z)", (8, 24));
        let state = xyz_state(&dag, [real(0.0), real(1.0), real(1.0)]);
        assert!(dag.solve_for(0, x, &state, &mut rng).is_empty());
    }

    #[test]
    fn solve_for_rejects_what_does_not_depend_on_the_variable() {
        let mut rng = Rng::from_seed(14);
        let real = |v| FloatingPoint::real_from_f64(v, 8, 24);
        for f in ["(fp.gt (fp.sub RNE x x) y)", "(fp.lt (fp.div RNE x x) z)"] {
            let (dag, [x, ..]) = xyz_dag(f, (8, 24));
            let state = xyz_state(&dag, [real(2.0), real(1.0), real(0.0)]);
            assert!(dag.solve_for(0, x, &state, &mut rng).is_empty(), "{f}");
        }
    }
}
