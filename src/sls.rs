//! The stochastic local search engine. Port of `sls.rkt`.
//!
//! Two strategies are provided, matching the Racket original:
//!   * [`sls`] — the WalkSAT-style search with extended bit-vector / FP
//!     neighborhoods and a random-walk diversification probability `wp`;
//!   * [`sls_vns`] — variable-neighborhood search cycling through the three
//!     FP move kinds (sign flip / exponent / significand). With `solve_moves` it
//!     leaves a local optimum by propagation ([`Dag::solve_for`]) instead of
//!     randomizing the whole assignment.
//!
//! Both are written as explicit loops (the Racket version recurses; Rust would
//! overflow the stack for large `max_steps`).
//!
//! Scoring goes through the hash-consed [`Dag`]: each strategy builds the DAG
//! once from the formula `f` (collapsing z3's let-sharing — see [`crate::dag`])
//! and keeps the value and score of every node for the current assignment. A
//! candidate move recomputes only the nodes it changes, and is then undone.

// Several `argmax`/weight loops index in parallel and must keep "first on ties"
// semantics, which reads more clearly as an indexed loop than an iterator chain.
#![allow(clippy::needless_range_loop)]

use crate::data::bitvec::BitVec;
use crate::data::eval::get_value;
use crate::data::fp::FloatingPoint;
use crate::data::value::{Assignment, Value};
use crate::dag::{Dag, Scorer, VarId};
use crate::parsing::parse::{bool_type, bv_type, bv_type_width, fp_type, fp_type_widths, Type};
use crate::rng::Rng;
use crate::score::ScoreNum;
use crate::sexp::Sexp;
use rug::Rational;
use std::collections::HashMap;

pub type VarInfo = HashMap<String, Type>;

#[derive(Debug)]
pub enum SolveResult {
    /// Satisfiable, with the model rendered as `(assert (= const var))` forms.
    Sat(Vec<Sexp>),
    Unknown,
}

impl SolveResult {
    pub fn is_sat(&self) -> bool {
        matches!(self, SolveResult::Sat(_))
    }
}

/// Search parameters (`c2` = score scaling constant, `wp` = walk probability).
pub struct Params {
    pub c2: Rational,
    pub max_steps: usize,
    pub wp: f64,
    /// When set, log the per-step formula score to stderr (`--debug`).
    pub debug: bool,
    /// When set, print `steps <n>` to stderr on a `sat` result (`--stats`).
    pub stats: bool,
    /// When set, guide the search with approximate `f64` scores instead of exact
    /// `Rational` (sat is still confirmed exactly). `--f64-score`.
    pub f64_score: bool,
    /// Only for [`sls_vns`]: at a local optimum, set one variable to a value that
    /// satisfies a random unsatisfied assertion, instead of randomizing the whole
    /// assignment. `--solve-moves`.
    pub solve_moves: bool,
    /// Like `solve_moves`, but choose among all values that satisfy the assertion
    /// ([`Dag::solve_range`]), and prefer values that do. `--solve-ranges`.
    pub solve_ranges: bool,
}

// ---------- assignment construction ----------

/// `(initialize/Assignment var-info)` — every variable set to all-zeros.
pub fn initialize_assignment(var_info: &VarInfo) -> Assignment {
    let mut asn = Assignment::new();
    for (name, ty) in var_info {
        asn.insert(name.clone(), zero_value(ty));
    }
    asn
}

fn zero_value(ty: &Type) -> Value {
    if bv_type(ty) {
        Value::BV(BitVec::initialize(bv_type_width(ty)))
    } else if fp_type(ty) {
        let (e, s) = fp_type_widths(ty);
        Value::FP(FloatingPoint::initialize(e, s))
    } else if bool_type(ty) {
        Value::BV(BitVec::initialize(1))
    } else {
        panic!("unsupported variable type: {ty}");
    }
}

/// `(randomize/Assignment var-info)` — every variable set to a random value.
pub fn randomize_assignment(var_info: &VarInfo, rng: &mut Rng) -> Assignment {
    // Sort keys for deterministic iteration order under a fixed seed
    // (mirrors `ordered-hash-keys`).
    let mut names: Vec<&String> = var_info.keys().collect();
    names.sort();
    let mut asn = Assignment::new();
    for name in names {
        let ty = &var_info[name];
        let v = if bv_type(ty) {
            Value::BV(BitVec::random(bv_type_width(ty), rng))
        } else if fp_type(ty) {
            let (e, s) = fp_type_widths(ty);
            Value::FP(FloatingPoint::random(e, s, rng))
        } else if bool_type(ty) {
            Value::BV(BitVec::random(1, rng))
        } else {
            panic!("unsupported variable type: {ty}");
        };
        asn.insert(name.clone(), v);
    }
    asn
}

// ---------- shared helpers ----------

fn average<S: ScoreNum>(scores: &[S]) -> S {
    let mut sum = S::zero();
    for s in scores {
        sum = sum + s.clone();
    }
    sum / S::from_count(scores.len())
}

/// All asserts satisfied. A satisfied assert scores exactly `one`, and scores
/// never exceed `one`, so `>= one` equals `== one` on the exact path; on the
/// f64 path it is the necessary *trigger* for an exact re-check (deep `∧`-mean
/// rounding can nudge a faint violation up to 1.0).
fn all_satisfied<S: ScoreNum>(scores: &[S]) -> bool {
    scores.iter().all(|s| *s >= S::one())
}

/// `(select/Assertion …)` — index of the highest-scoring *unsatisfied* assertion.
fn select_assertion_idx<S: ScoreNum>(scores: &[S]) -> usize {
    let neg_one = S::zero() - S::one();
    let key = |s: &S| -> S {
        if *s < S::one() {
            s.clone()
        } else {
            neg_one.clone()
        }
    };
    let mut best = 0;
    let mut best_key = key(&scores[0]);
    for i in 1..scores.len() {
        let k = key(&scores[i]);
        if k > best_key {
            best_key = k;
            best = i;
        }
    }
    best
}

/// The highest-scoring move (first on ties), if it scores more than `curr`.
fn best_improving_move<S: ScoreNum>(
    dag: &Dag,
    c: &S,
    state: &mut Scorer<S>,
    moves: &[(VarId, Value)],
    curr: &S,
    objective: impl Fn(&[S]) -> S,
) -> Option<usize> {
    let mut best = None;
    let mut best_score = curr.clone();
    for (i, (var, nv)) in moves.iter().enumerate() {
        let s = dag.try_move(c, *var, nv, state, |after| objective(after.scores()));
        if s > best_score {
            best_score = s;
            best = Some(i);
        }
    }
    best
}

/// Set `var := nv` in both the assignment and the scored state.
fn apply_move<S: ScoreNum>(
    dag: &Dag,
    c: &S,
    state: &mut Scorer<S>,
    assignment: &mut Assignment,
    (var, nv): (VarId, Value),
) {
    dag.make_move(c, var, &nv, state);
    *assignment
        .get_mut(dag.var_name(var))
        .expect("candidate variable present in assignment") = nv;
}

/// Whether `assignment` is a model. The scores that guide the search are only a
/// hint: before `sat` is reported, every assert is evaluated again from scratch
/// with exact scores.
fn is_model<S: ScoreNum>(dag: &Dag, c2: &Rational, state: &Scorer<S>, assignment: &Assignment) -> bool {
    all_satisfied(state.scores()) && all_satisfied(&dag.assert_scores(c2, assignment))
}

// ---------- WalkSAT-style SLS ----------

pub fn sls(
    var_info: &VarInfo,
    f: &Sexp,
    params: &Params,
    mut assignment: Assignment,
    rng: &mut Rng,
) -> SolveResult {
    let dag = Dag::build(f, var_info);
    let c = &params.c2;
    let mut state = dag.scorer(c, &assignment);
    for step in 0..params.max_steps {
        if is_model(&dag, &params.c2, &state, &assignment) {
            if params.stats {
                eprintln!("steps {step}");
            }
            return SolveResult::Sat(dag.models(&assignment));
        }

        let curr_score = average(state.scores());
        if params.debug {
            eprintln!("[sls] step {step}: score {:.6}", curr_score.to_f64());
        }
        let cand_idx = select_assertion_idx(state.scores());

        // Extended neighborhood of every candidate variable, as cheap
        // `(var, value)` moves scored in place (no per-neighbor assignment copy).
        let mut moves: Vec<(VarId, Value)> = Vec::new();
        for &var in dag.assert_vars(cand_idx) {
            let val = get_value(&assignment, dag.var_name(var));
            moves.extend(extended_neighbor_values(val, rng).into_iter().map(|nv| (var, nv)));
        }

        let chosen = if moves.is_empty() {
            None
        } else if rng.coin_flip(params.wp) {
            // Random walk: take any neighbor regardless of score.
            Some(rng.below(moves.len()))
        } else {
            best_improving_move(&dag, c, &mut state, &moves, &curr_score, average)
        };

        match chosen {
            Some(i) => apply_move(&dag, c, &mut state, &mut assignment, moves.swap_remove(i)),
            None => {
                assignment = randomize_assignment(var_info, rng);
                dag.reset(c, &assignment, &mut state);
            }
        }
    }
    SolveResult::Unknown
}

// ---------- variable-neighborhood search ----------

/// How often `--solve-moves` randomizes one variable instead of solving for one, so
/// that every value stays reachable.
const SOLVE_RANDOM: f64 = 0.1;

/// The `--solve-moves` step at a local optimum: pick a random unsatisfied assertion and,
/// among the values that should satisfy it for one of its variables, the one that leaves
/// the best score, even if that is lower than now. With `ranges` (`--solve-ranges`), values
/// that do satisfy it come first. Falls back to a random value for one variable. `None` if
/// the assertion has no variables.
fn solve_move<S: ScoreNum>(
    dag: &Dag,
    c: &S,
    state: &mut Scorer<S>,
    rng: &mut Rng,
    ranges: bool,
) -> Option<(VarId, Value)> {
    let open: Vec<usize> =
        (0..dag.num_asserts()).filter(|&i| state.scores()[i] < S::one()).collect();
    if open.is_empty() {
        return None; // only `f64` rounding can cause this during the search
    }
    let target = open[rng.below(open.len())];
    let vars = dag.assert_vars(target);
    if vars.is_empty() {
        return None;
    }
    let mut best: Option<((bool, S), VarId, Value)> = None;
    if !rng.coin_flip(SOLVE_RANDOM) {
        for &var in vars {
            let values = if ranges {
                dag.solve_range(target, var, state, rng)
            } else {
                dag.solve_for(target, var, state, rng)
            };
            for value in values {
                if value == *dag.var_value(var, state) {
                    continue;
                }
                let score = dag.try_move(c, var, &value, state, |after| {
                    let satisfied = ranges && after.scores()[target] >= S::one();
                    (satisfied, average(after.scores()))
                });
                if best.as_ref().is_none_or(|(s, ..)| score > *s) {
                    best = Some((score, var, value));
                }
            }
        }
    }
    Some(match best {
        Some((_, var, value)) => (var, value),
        None => {
            let var = vars[rng.below(vars.len())];
            let value = match dag.var_value(var, state) {
                Value::BV(b) => Value::BV(BitVec::random(b.width, rng)),
                Value::FP(f) => Value::FP(FloatingPoint::random(f.exp_width, f.sig_width, rng)),
            };
            (var, value)
        }
    })
}

pub fn sls_vns(
    var_info: &VarInfo,
    f: &Sexp,
    params: &Params,
    assignment: Assignment,
    rng: &mut Rng,
) -> SolveResult {
    if params.f64_score {
        sls_vns_with::<f64>(var_info, f, params, assignment, rng)
    } else {
        sls_vns_with::<Rational>(var_info, f, params, assignment, rng)
    }
}

/// [`sls_vns`] guided by scores of type `S`.
fn sls_vns_with<S: ScoreNum>(
    var_info: &VarInfo,
    f: &Sexp,
    params: &Params,
    mut assignment: Assignment,
    rng: &mut Rng,
) -> SolveResult {
    let dag = Dag::build(f, var_info);
    let c = &S::from_rational(&params.c2);
    let mut state = dag.scorer(c, &assignment);
    let nc = 3u32;
    let mut ni = 1u32;
    for step in 0..params.max_steps {
        if is_model(&dag, &params.c2, &state, &assignment) {
            if params.stats {
                eprintln!("steps {step}");
            }
            return SolveResult::Sat(dag.models(&assignment));
        }

        let curr_score = average(state.scores());
        if params.debug {
            eprintln!("[vns] step {step} (ni={ni}): score {:.6}", curr_score.to_f64());
        }
        let cand_idx = select_assertion_idx(state.scores());

        let mut moves: Vec<(VarId, Value)> = Vec::new();
        for &var in dag.assert_vars(cand_idx) {
            let val = get_value(&assignment, dag.var_name(var));
            moves.extend(vns_neighbor_values(val, ni, rng).into_iter().map(|nv| (var, nv)));
        }

        match best_improving_move(&dag, c, &mut state, &moves, &curr_score, average) {
            Some(i) => {
                apply_move(&dag, c, &mut state, &mut assignment, moves.swap_remove(i));
                ni = 1;
            }
            None if ni < nc => ni += 1, // same assignment, next neighborhood
            None => {
                let solved = if params.solve_moves || params.solve_ranges {
                    solve_move(&dag, c, &mut state, rng, params.solve_ranges)
                } else {
                    None
                };
                match solved {
                    Some(mv) => apply_move(&dag, c, &mut state, &mut assignment, mv),
                    None => {
                        assignment = randomize_assignment(var_info, rng);
                        dag.reset(c, &assignment, &mut state);
                    }
                }
                ni = 1;
            }
        }
    }
    SolveResult::Unknown
}

// ---------- paper heuristics: UCB selection, PAWS weights, restarts ----------
//
// Addresses the non-urgent Racket TODO "SLS heuristics in the original paper"
// (Fröhlich et al., §4). Three techniques layered onto the WalkSAT search:
//   * UCB-style assertion selection (Agrawal 1995);
//   * additive PAWS assertion weighting (Thornton et al. 2004);
//   * an exponential (Luby-like) restart schedule.

/// Paper UCB exploration constant `c2`.
const UCB_C2: f64 = 20.0;
/// Paper restart base `c4`.
const RESTART_C4: u64 = 100;
/// Paper smoothing probability `sp`.
const SMOOTH_SP: f64 = 0.05;

/// Paper weight delta `c3 = 0.025 = 1/40`.
fn weight_delta() -> Rational {
    Rational::from((1, 40))
}

/// `maxSteps(i) = c4` (i odd) or `c4·2^{i/2}` (i even).
fn restart_round_steps(i: u64) -> u64 {
    if i % 2 == 1 {
        RESTART_C4
    } else {
        RESTART_C4.saturating_mul(1u64 << (i / 2))
    }
}

fn weighted_score(weights: &[Rational], assert_scores: &[Rational]) -> Rational {
    let mut sum = Rational::from(0);
    for (w, s) in weights.iter().zip(assert_scores) {
        sum += Rational::from(w * s);
    }
    sum
}

/// UCB assertion selection among the unsatisfied assertions.
fn select_assertion_ucb(assert_scores: &[Rational], selected: &[u64], moves: u64) -> usize {
    let ln_moves = (moves as f64).max(1.0).ln();
    let mut best = None;
    let mut best_pri = f64::NEG_INFINITY;
    for (i, s) in assert_scores.iter().enumerate() {
        if *s >= 1 {
            continue; // only unsatisfied assertions
        }
        // An unexplored assertion is selected first.
        if selected[i] == 0 {
            return i;
        }
        let pri = s.to_f64() + UCB_C2 * (ln_moves / selected[i] as f64).sqrt();
        if pri > best_pri {
            best_pri = pri;
            best = Some(i);
        }
    }
    best.expect("at least one unsatisfied assertion")
}

/// WalkSAT search augmented with the paper's heuristics. `initial` seeds the
/// first round; restarts re-randomize the assignment while retaining the
/// assertion weights and UCB statistics.
pub fn sls_heuristics(
    var_info: &VarInfo,
    f: &Sexp,
    params: &Params,
    initial: Assignment,
    rng: &mut Rng,
) -> SolveResult {
    let dag = Dag::build(f, var_info);
    let c = &params.c2;
    let mut state = dag.scorer(c, &initial);
    let n = dag.num_asserts();
    let mut weights = vec![Rational::from(1); n];
    let mut selected = vec![0u64; n];
    let mut moves: u64 = 0;
    let budget = params.max_steps as u64;
    let mut round: u64 = 1;
    let mut first = Some(initial);

    while moves < budget {
        let round_steps = restart_round_steps(round).min(budget - moves);
        let mut assignment = first
            .take()
            .unwrap_or_else(|| randomize_assignment(var_info, rng));
        dag.reset(c, &assignment, &mut state);

        for _ in 0..round_steps {
            moves += 1;
            if is_model(&dag, &params.c2, &state, &assignment) {
                if params.stats {
                    eprintln!("steps {moves}");
                }
                return SolveResult::Sat(dag.models(&assignment));
            }

            let cand_idx = select_assertion_ucb(state.scores(), &selected, moves);
            selected[cand_idx] += 1;
            let curr_w = weighted_score(&weights, state.scores());
            if params.debug {
                eprintln!("[heur] move {moves} round {round}: wscore {:.4}", curr_w.to_f64());
            }

            let mut moves_list: Vec<(VarId, Value)> = Vec::new();
            for &var in dag.assert_vars(cand_idx) {
                let val = get_value(&assignment, dag.var_name(var));
                moves_list.extend(extended_neighbor_values(val, rng).into_iter().map(|nv| (var, nv)));
            }

            let chosen = if moves_list.is_empty() {
                None
            } else if rng.coin_flip(params.wp) {
                Some(rng.below(moves_list.len()))
            } else {
                best_improving_move(&dag, c, &mut state, &moves_list, &curr_w, |scores| {
                    weighted_score(&weights, scores)
                })
            };

            match chosen {
                Some(i) => {
                    apply_move(&dag, c, &mut state, &mut assignment, moves_list.swap_remove(i))
                }
                None => {
                    // PAWS weight update on randomization.
                    let one = Rational::from(1);
                    let assert_scores = state.scores();
                    if rng.coin_flip(1.0 - SMOOTH_SP) {
                        for i in 0..n {
                            if assert_scores[i] < one {
                                weights[i] += weight_delta();
                            }
                        }
                    } else {
                        for i in 0..n {
                            if assert_scores[i] == one {
                                let w = &weights[i] - weight_delta();
                                weights[i] = if w < one { one.clone() } else { w };
                            }
                        }
                    }
                    assignment = randomize_assignment(var_info, rng);
                    dag.reset(c, &assignment, &mut state);
                }
            }
        }
        round += 1;
    }
    SolveResult::Unknown
}

// ---------- neighborhood relations ----------

/// `(get/extended-neighbors v)`.
fn extended_neighbor_values(v: &Value, rng: &mut Rng) -> Vec<Value> {
    match v {
        Value::BV(b) => b.extended_neighbors().into_iter().map(Value::BV).collect(),
        Value::FP(f) => f
            .extended_neighbors(rng)
            .into_iter()
            .map(Value::FP)
            .collect(),
    }
}

/// `(get/fp-neighbors val ni)` — VNS moves (FP only, as in the Racket original).
fn vns_neighbor_values(v: &Value, ni: u32, rng: &mut Rng) -> Vec<Value> {
    match v {
        Value::FP(f) => f.neighbors(ni, rng).into_iter().map(Value::FP).collect(),
        Value::BV(_) => panic!("variable-neighborhood search supports floating-point variables only"),
    }
}
