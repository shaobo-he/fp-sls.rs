# fp-sls — OL1V3R in Rust

A Rust port of [OL1V3R](https://github.com/soarlab/OL1V3R), an incomplete
stochastic-local-search (SLS) solver for quantifier-free bit-vector and
floating-point SMT (`QF_BV` / `QF_FP`). It reimplements

> A. Fröhlich, A. Biere, C. M. Wintersteiger, Y. Hamadi.
> *Stochastic Local Search for Satisfiability Modulo Theories.* AAAI 2015.

directly on the theory level: parse an SMT-LIB formula, put it in negation
normal form, and then run a score-guided local search over assignments to the
bit-vector / floating-point variables, escaping local optima with random walks
and randomization.

This port is faithful to the original Racket implementation, additionally
addresses the repository's `TODOs.md`, and fixes two latent bugs found along the
way (see [Deviations](#deviations-from-the-racket-original)).

## Building

The numeric core uses [`rug`](https://crates.io/crates/rug) (GMP/MPFR/MPC).
`rug` builds GMP and MPFR from source, so a C toolchain is required: `cc`, `m4`,
and `make`. Then:

```sh
cargo build --release
```

The binary is `target/release/fp-sls`. The default simplification preprocessing
(see [below](#preprocessing-no-jfs-dependency)) and the `--try-real-models` /
`--elim-eqs` options shell out to a [`z3`](https://github.com/Z3Prover/z3) binary
on `PATH`; without it they degrade gracefully (the raw input is used).

## Usage

```
fp-sls [options] <file.smt2>

  --seed <n>                 RNG seed (1..2^31-1)                  [default 1]
  --c2 <r>                   score scaling constant in [0,1]       [default 1/2]
  --wp <p>                   diversification probability in [0,1]  [default 0.001]
  --step <n>                 number of search steps                [default 200]
  --initialize-with-random   start from random values (else all 0s)
  --try-real-models          seed search from a Z3 real-relaxation model
  --relax-real-model         with --try-real-models: if the relaxation is unsat, leave
                             out the assertions that contradict each other
  --vns                      use variable-neighborhood search
  --solve-moves              with --vns: when stuck, solve an unsatisfied assertion
                             for one variable instead of randomizing all
  --solve-ranges             like --solve-moves, but consider all values that satisfy
                             the assertion, and take rounding into account
  --heuristics               use the paper's heuristics (UCB + PAWS + restarts)
  --no-simplify              skip the default z3 simplification (jfs-opt equivalent)
  --elim-eqs                 also preprocess with Z3's solve-eqs tactic
  --print-models             print the model when sat
  --debug                    log per-step score to stderr
  --stats                    print `steps <n>` to stderr on a sat result
```

With `--solve-moves`, a stuck VNS search picks a random unsatisfied assertion and
computes, for each of its variables, a value that should satisfy it, by inverting the
operations between the variable and the comparison as if they were exact and also
trying the two neighboring floats. It takes the value that leaves the best score, even
if that is lower than before. 10% of the time, or if nothing can be inverted, it gives
one variable a random value instead. Without the option the search is unchanged.

`--solve-ranges` replaces `--solve-moves` by a more precise version. It inverts each
operation together with its rounding, and for every value that satisfies the assertion
instead of one, which bisection over the floats makes possible for any monotone
operation. For example, `x + y = y` holds for every `x` up to half an ulp of `y`, not only
for zero. The search tries the end of the range nearest to the current value, a random
value inside, and the other end, and prefers those that do satisfy the assertion.

Such constraints have no solution over the reals if `x` must not be zero, so
`--try-real-models` finds no starting point. With `--relax-real-model`, FP-SLS then asks Z3
for an unsat core, leaves out its assertions, and repeats this until the rest has a
solution, all within the usual time limit for Z3. The search starts there and has to
satisfy only the assertions that were left out.

It prints `sat` (optionally followed by the model) or `unknown`. As an
incomplete solver it never reports `unsat`.

### Preprocessing (no JFS dependency)

By default the input is simplified with z3 before search. The NSV'19 paper
preprocessed benchmarks with JFS's `jfs-opt` tool; that tool's standard pipeline
is really just two z3 tactics — `simplify` (with `bv_ite2id=true`) and
`propagate-values` — with the remaining passes (and-hoist, true/duplicate
elimination, contradiction→false) performed for free by z3's `(apply …)`
machinery. So we reproduce `jfs-opt` with a single z3 tactic and **no JFS (LLVM/
clang) build**: strip `(check-sat)`, apply
`(then (! simplify :bv_ite2id true) propagate-values …)`, and rebuild the query
from the resulting goal. This is on by default (disable with `--no-simplify`),
folds away constructs the evaluator doesn't handle natively (e.g. a constant
`ite`), and uses `propagate-values` rather than `solve-eqs` so no declared
variable is substituted away. It falls back to the raw input if z3 is absent.

```sh
fp-sls --step 10000 --print-models tests/smt/schanda/spark/incorrect_reordering.smt2
```

## Architecture

The module layout mirrors the Racket repository for traceability:

| Rust | Racket | role |
|------|--------|------|
| `src/data/bitvec.rs` | `data/bit-vec.rkt` | bit-vectors, arithmetic, neighborhoods |
| `src/data/fp.rs` | `data/fp.rkt` | IEEE floats (arbitrary format), in hardware or over MPFR |
| `src/data/eval.rs` | `data/eval.rkt` | term evaluator |
| `src/data/value.rs` | — | the `BV \| FP` runtime value |
| `src/score.rs` | `score.rkt` | the scoring function |
| `src/dag.rs` | — | hash-consed formula DAG for compact, cached scoring |
| `src/sls.rs` | `sls.rkt` | the SLS / VNS / heuristic search loops |
| `src/parsing/reader.rs` | reader in `parsing/parse.rkt` | SMT-LIB s-expression reader |
| `src/parsing/parse.rs` | `parsing/parse.rkt` | assertions, types, variable collection |
| `src/parsing/transform.rs` | `parsing/transform.rkt` | NNF, simplify, constant folding, let-elim |
| `src/z3.rs` | `fp2real.rkt`, `elim-eqs.rkt` | optional Z3-backed helpers |
| `src/main.rs` | `main.rkt` | CLI |

### Key design decisions

* **Hardware arithmetic for Float32 and Float64.** Values of these formats are
  stored as `f32`/`f64`, and operations in `roundNearestTiesToEven` run on the
  hardware, which rounds them as IEEE 754 requires. Every other rounding mode and
  format uses the MPFR path below. Tests compare the hardware results with that path
  and with an exact rational oracle.
* **MPFR fast path with format-exact boundary rounding.** Racket's
  `math/bigfloat` is MPFR; the port uses `rug::Float` at the destination
  significand width for the common normal-result path. RNA and subnormal results
  use an explicit single-rounding grid path, avoiding both MPFR's directed
  away-from-zero mode (which is not nearest-ties-away) and subnormal
  double-rounding. Overflow is selected explicitly by mode and sign for arbitrary
  `(exp, sig)` formats (Float16/32/64/128 and beyond).
* **Exact rational scores.** All scores are `rug::Rational`, so `argmax` and the
  improvement test are exact. This realizes the Racket TODO *"add types to score
  functions (they should be rational rather than floating point)"*.
* **Reproducibility.** `--seed` seeds a `StdRng`; runs are deterministic for a
  fixed seed (but do not bit-match Racket's generator).
* **Hash-consed scoring DAG.** z3's `simplify` can emit a heavily `let`-shared
  formula — millions of `Sexp` nodes for deeply-unrolled benchmarks. `src/dag.rs`
  builds it once into a compact node array, resolving each `let` reference to a
  shared node id instead of re-expanding the tree (a 1.2 M-node tree collapses to
  ~2,800 distinct nodes), which removes a preprocessing memory blow-up and makes
  the large `sin`/`gaussian` instances tractable. Scores are identical to the
  recursive `score.rs` (a test cross-checks them).
* **Incremental move scoring.** The search keeps the value and score of every DAG
  node. Trying a move recomputes only the nodes above the changed variable, stops
  where a value or score stays the same, and then undoes the changes. Before `sat`
  is reported, the whole formula is evaluated again from scratch with exact scores.

## Addressing `TODOs.md`

| TODO | status |
|------|--------|
| (urgent 1–3) FP score / FP evaluator / parser fixes | already struck through upstream; ported and verified |
| **urgent 7** — rational score types | **done**: scores are `rug::Rational` throughout |
| **urgent 6** — add tests | **done**: unit tests (`src/data/fp.rs`) + integration tests with model validation (`tests/integration.rs`) |
| **urgent 4 / 5** — try Z3 SLS, FP→BV on Z3 SLS | a parallel comparison harness is provided (`bench/run.sh`); see [Benchmarks](#benchmarks). Z3's SLS engine is QF_BV-only, so it cannot take these QF_FP inputs directly — the harness compares against Z3's default tactic and exercises `sls.enable=true` for QF_BV inputs |
| **non-urgent 1** — SLS heuristics from the paper | **done** (`--heuristics`): UCB assertion selection, additive PAWS assertion weights, and an exponential restart schedule (§4 of the paper) |

The open research questions in `QUESTIONS.md` (good FP score/neighborhood
design, etc.) are left as-is; they are not actionable code changes.

## Deviations from the Racket original

* **Bug fix — `score.rkt:210`.** The clause for un-negated `fp.gt` dropped its
  `env` argument (`(score2 op1 op2 assignment (score/fpgt c))`), an arity error
  that crashes on any positive `fp.gt`. Fixed here.
* **Bug fix — `eval.rkt` `let`.** The evaluator's `let` case called `eval` with
  two arguments instead of three, crashing whenever a `let` survived inside a
  term operand. The port implements the intended three-argument behaviour.
* **`remove-const-bv2fp` is wired into the pipeline.** The Racket `main` omitted
  it, so the ubiquitous `((_ to_fp e s) (_ bv… w))` bit-pattern constants were
  not folded. Folding them (matching parser TODO #3) lets more inputs run.
* **`bvudiv` / `bvurem`.** Implemented with correct SMT-LIB semantics
  (division/remainder by zero defined); the Racket `bvudiv` used exact rational
  `/` and `bvurem` was unimplemented. Not exercised by the QF_FP benchmarks.
* The unused `remove-equalities` helper is intentionally omitted.

## Benchmarks

`bench/run.sh <dir> [step] [seed] [timeout] [jobs]` runs this solver and Z3 over
a tree of `.smt2` files in parallel, streaming results and a summary. On the
[QF_FP_OPT](https://github.com/shaobo-he/QF_FP_OPT) set used by OL1V3R
(51 instances, 30 s timeout, `--step 10000 --seed 1`):

```
fp-sls : sat=49  unknown=1  timeout=0  error/unsupported=1
z3     : sat=23  timeout=27  error=1
both definitively sat (agreement): 21
```

This reproduces the paper's central observation: SLS finds models quickly on
many satisfiable floating-point instances, while bit-blasting (Z3's default)
times out on 27 of them. Z3 is a *complete* solver, so `timeout` means "did not
finish in 30 s", not "cannot solve" — the comparison is about speed on
satisfiable instances. Where both return a definitive `sat`, they agree.

The single `unknown` is `average_6.smt2` (a precision counterexample needing a
specific witness — solvable at a larger `--step` budget); the single `error` is
`protected_divide.smt2`, which uses `ite` (see [Limitations](#limitations)).

### SMT-COMP 2025 QF_FP (single-query)

Evaluated on the SMT-COMP 2025 QF_FP single-query set. The competition set is 275
benchmarks; since this is a *satisfiability-only* SLS solver (it finds models, it
cannot prove `unsat`), the 124 `unsat` instances are removed, leaving **151**
(147 `sat` + 4 `unknown`, per the competition status). Run with all flags
(`--heuristics --elim-eqs --try-real-models`), **15 min / 4 GB per benchmark**,
in parallel, each benchmark sandboxed in its own cgroup:

```
solved 139 / 147 satisfiable  (95%)
+ found models for 2 of the 4 competition-"unknown" instances (proving them sat)
= 141 sat,  9 timeout,  1 error
```

**Every one of the 141 models was independently validated by cvc5** — re-checked
against the *original* formula (cvc5 is independent of the z3 used only for
preprocessing). All 141 returned `sat`: **zero spurious models**, confirming the
search, the z3 simplification chain, the rounding-mode handling and the model
output are sound end-to-end.

The 8 satisfiable misses are `protected_divide` (an `ite` over FP variables —
unsupported, see [Limitations](#limitations)), six heavily-unrolled `sin`/`sin2`
instances, and one large `test_v7…`. The sine instances are where the hash-consed
[DAG](#architecture) is essential: z3's `simplify` emits them as ~1.2 M-node
`let`-shared trees, which the DAG collapses to ~2,800 distinct nodes — so they run
in a few hundred MB instead of exhausting memory.

For context, the SMT-COMP 2024/2025 leaders solved **136–142 satisfiable**
instances each (cvc5 139/142, Bitwuzla 136/140) on the full 275-benchmark mix at
**20 min / 20–30 GB**. This port's **139 SAT** sits in that same band on a tighter
budget — but it is sat-only, so on *total* solved (sat + unsat) a complete solver
like Bitwuzla (255) is out of reach, and the satisfiable subsets are not
byte-identical, so this is a ballpark comparison, not a head-to-head.

### Comparison with the Racket original

`bench/compare_racket.sh <dir> [step] [seed] [timeout] [jobs]` runs this port and
the original Racket OL1V3R (compiled with `raco make`) on the same files, same
flags and `--step`/`--seed`.

**Baseline vs baseline** (no flags), 51-file set:

* **Same answers** — both solve the same instances (small differences are
  random-seed luck at a fixed step budget; the two use different RNGs).
* **The port is much faster.** Mean wall-clock on commonly-solved instances:
  ~0.4 s (Rust) vs ~2.8 s (Racket). The Racket figure includes a ~0.36 s
  interpreter-startup floor (Rust's is ~1 ms); even subtracting it, the
  search-time speed-up is **20–50× on the harder instances** (e.g.
  `test_v3_r8_vr10…`: 0.72 s vs 14.2 s) — compiled Rust + GMP rationals vs the
  Racket VM, same algorithm and same MPFR backend.

**All shared flags** (`--vns --elim-eqs --try-real-models`) on both: the two
tools **agree on 50/51** (the 51st is `protected_divide`, which uses `ite` —
both fail), mean **0.03 s (Rust) vs 0.62 s (Racket)**. This required a
z3-compatibility fix to the Racket original, whose z3-output parsing predated
current z3 (`get-model` model format, the `/0` division function, and inputs
without `(check-sat)`); the fix is merged upstream into
[soarlab/OL1V3R](https://github.com/soarlab/OL1V3R). `src/z3.rs` here carries the
analogous `--elim-eqs` soundness fix.

Notes on a fully like-for-like comparison:

* `--heuristics` exists **only in this port** (it implements the Racket repo's
  proposed-but-unimplemented future work), so it is excluded from parity runs.
* `--vns` is an alternative neighborhood strategy, not a strict speed-up — on
  this set it solves slightly fewer instances than the default within a budget.

## Testing

```sh
cargo test          # unit tests (FP/IEEE) + end-to-end solve + model validation
cargo clippy        # lints
```

`tests/integration.rs` solves real benchmarks and *validates* each returned
model by reconstructing the assignment and checking the formula scores to
exactly 1.

## Rounding modes

Unlike the Racket original (which ignored the rounding-mode argument and always
rounded to nearest), the evaluator **honors the rounding mode** of every FP
operation. Float32 and Float64 use the hardware for `roundNearestTiesToEven`. The
normal-result fast path for everything else uses MPFR for
`roundNearestTiesToEven`, `roundTowardZero`, and
`roundToward{Positive,Negative}`. Because MPFR's away-from-zero mode is
directed rather than nearest-ties-away, `roundNearestTiesToAway` uses the
explicit single-rounding path. Overflow is selected by mode and sign (for
example, toward zero yields max-normal rather than ∞). A *non-constant* rounding
mode is rejected instead of silently being treated as nearest.

A `RoundingMode` **variable** is not searched but **enumerated**: the solver
tries each of the five constants in its place (cartesian product for several
variables, `roundNearestTiesToEven` first), reporting `sat` as soon as one
combination succeeds — sound *and* complete over rounding modes. The chosen mode
is included in the printed model.

Subnormal outputs are rounded once onto the destination grid, avoiding the
one-ULP double-rounding error inherited from OL1V3R. An executable Isabelle/HOL
reference model and IEEE soundness development live in
[`isabelle/`](isabelle/README.md). The theorems establish the HOL model's
correctness; refinement from the compiled Rust/Rug implementation remains a
separate proof obligation. They do not cover the hardware arithmetic, which is
tested instead.

## Limitations

These match the Racket original (the evaluator is deliberately partial):

* No `ite`, `concat`, `extract`, shifts, or bit-vector↔float reinterpretation of
  *variables* in the evaluator. Such inputs abort with `unsupported operation`.
  (`--simplify`, on by default, folds away constructs z3 can eliminate — e.g. a
  constant `ite` — but a genuine `ite` over variables survives.)
* `fp.fma`, `fp.rem`, `fp.roundToIntegral`, `fp.min`/`max`/`abs` are not
  implemented.
* `--vns` supports floating-point variables only.
* Incomplete solver: only `sat` / `unknown` are reported, never `unsat`.

## License

The original OL1V3R is released under the CRAPL. This port is provided under the
MIT license; see `Cargo.toml`.
