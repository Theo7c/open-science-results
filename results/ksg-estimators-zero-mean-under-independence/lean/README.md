# Lean formalisation of Theorem 1, Corollary 2, PROOF.md 6a, 6b and Theorem 2

*AI-written and AI-checked. No human peer review. No claim of novelty.*

The printed axioms of all listed results are only Lean's standard three: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide` or new axiom.
GPT 6.2 Sol (OpenAI) compared the definitions and statements with the source on 31 December 2026 (see [REVIEWS.md](../REVIEWS.md)).

No error in the written proof turned up. Lean checked the route below, not PROOF.md's text line by line.

## Verified statements
`N = n + 1`, `1 ≤ k ≤ n`. `E`, `F`: finite-dimensional real normed spaces (any norms); joint distance is the max.
`psi m` is the real part of Mathlib's `Complex.digamma m`. `ksg1`, `ksg2` are eqs. (8), (9) on one sample
(`SB10/Defs.lean`). The sample law is `Measure.pi fun _ : Fin (n+1) => μ.prod ν` (iid points, X independent of Y).

| Name | Statement | File |
|---|---|---|
| `corollary2_first`, `corollary2_second` | `NoTiesCross x y` implies the sum of `ksg_ k x (y ∘ σ)` over all `σ` is 0 | Shuffle |
| `theorem1_first`, `theorem1_second` | μ, ν probability measures and no ties a.s.: `ksg_` is integrable and has integral 0 | Independent |
| `ae_noTies_of_nullSpheres` | null spheres for μ and ν give no ties a.s. | NoTies |
| `theorem1_densities` | μ, ν with densities (nontrivial spaces): both integrable with mean 0 | NoTies |
| `exists_noTiesCross` | the hypothesis of Corollary 2 is satisfiable for every N (uniform [0,1]) | NoTies |

Integrability is stated on purpose: without it an integral of 0 would be empty in Lean.

## PROOF.md 6a: the literal "only if" fails at k = N-1 (builds, 30 Dec 2026)
In `SB10/LastK.lean`. Printed axioms: the same three only.

| Name | Statement |
|---|---|
| `lastK_zero` | a sample with `NoTies` and N >= 2: `ksg1` and `ksg2` at k = N-1 are 0 |
| `lastK_mean_zero` | any joint law (no independence assumed) with no ties a.s.: both integrable with mean 0 |
| `lastK_counterexample` | for every N >= 2 there is a joint law on R x R with a density, X and Y dependent, both means 0 |

The dependent law used is the equal mix of the uniform laws on [0,1]^2 and [1,2]^2. PROOF.md's example (a Gaussian
pair, correlation 1/2, I = (1/2)log(4/3)) is **not** formalised, nor is mutual information, nor the side remarks of 6a
(I1 = 1/(N-1) for Y = X; what weaker tie rule is enough).

## PROOF.md 6b: a dependent circle law with both means 0 at N = 3, k = 1 (builds, 31 Dec 2026)
In `SB10/Circle.lean`. Printed axioms: the same three only. `circleLaw t` is the law on (R/Z) x (R/Z), arc distance,
with density 1 + t cos 2pi(x + 2y).

| Name | Statement |
|---|---|
| `prob_circleLaw` | for 0 <= t <= 1 it is a probability law |
| `circle_dependent` | for 0 < t <= 1 it is not the product of its marginals |
| `circle_noTies` | iid points from it have no distance ties a.s., any N |
| `W_eq` | N = 3, k = 1, four different distances: each centre's contribution is the table value F1 or F2 |
| `circle_means_zero` | for 0 <= t <= 1 both estimators have integral 0 at N = 3, k = 1 |

The last step is shorter than PROOF.md's: the two terms with the centre vanish by the symmetry
alpha -> 1 - alpha, beta -> 1 - beta (all four values at once), so `w_B` is never computed. PROOF.md's calculation of
`w_B` is therefore **not** checked. Also not formalised: mutual information, and the Euclidean embedding of the same
example into R^2 x R^2.

## CONVERSE.md Theorem 2 and its corollary (builds, 31 Dec 2026)
In `SB10/Limit.lean` (Step 1) and `SB10/Converse.lean` (Steps 2 to 4). Printed axioms: the same three only.
`ρ` is the joint law of (X, Y) on E x F with the max norm; `ρ.fst`, `ρ.snd` the laws of X and Y; `I1 ρ n k`,
`I2 ρ n k` the means at N = n+1. Assumed: `NullSpheres` for both marginals. No joint density.

| Name | Statement |
|---|---|
| `theorem2` | if ρ is not the product of its marginals: there is α0 in (0,1] such that for almost every α in (0, α0), for all large N, 1 <= k <= N-1, I1 > 0 and I2 > 0, k = floor(αN) |
| `corollary_converse_first`, `corollary_converse_second` | I1 (or I2) zero at every (N, k) with 1 <= k <= N-1 implies ρ = ρ.fst x ρ.snd |
| `tendsto_I1` | Step 1: for α in (0,1) regular at a.e. centre, I1(N, floor(αN)) -> E φ_α |
| `integrable_ksg_law` | both estimators are integrable under any joint law, so the means are genuine |

The written setting also assumes no distance ties; here that follows from the null spheres (`ae_distinct`).
Step 3 takes a shortcut: it shows E φ_α > 0 for small α using -log h >= 1 - h (h = d(product)/d(joint)), and does
**not** formalise mutual information or the bound liminf E φ_α >= I(X, Y).

## Not covered
General metric spaces; tied data; Theorems 3 and 4, Corollary 2 and Remark 5 of CONVERSE.md; mutual information;
the general hand checks (PROOF.md 5, beyond the N = 3 table in `W_eq`); the Euclidean version of 6b;
the stronger per-point conditional statement in Theorem 1; anything about spread or single samples.

## Route (differs slightly from PROOF.md, same ideas)
- The square identity (2) is proved by counting both sides as `(j+1)·R` and `(i+1)·R`.
- Path independence uses a potential function and a sum over the grid instead of swapping steps.
- Theorem 1 is derived from Corollary 2: shuffling the y's does not change the law of an independent sample.

## How to build (from this folder)
    RECHECK=1 MATHLIB_PACKAGES=<packages folder of a built Mathlib> ./build.sh

Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. This compiles every module and replays each with `leanchecker`.
The saved record is [check.log](check.log).
