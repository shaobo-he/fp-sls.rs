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

    /// The variables that assert `i` depends on.
    pub fn assert_vars(&self, i: usize) -> &[VarId] {
        &self.assert_vars[i]
    }

    pub fn var_name(&self, var: VarId) -> &str {
        &self.vars[var as usize]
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parsing::parse::{get_assertions, get_formula, get_var_info, prepare_formula};
    use crate::parsing::reader::read_all;
    use crate::rng::Rng;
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
}
