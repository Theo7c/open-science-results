# Lean proof of Theorem 1's mean-zero result and of Corollary 2

*AI-written and AI-checked. No human peer review. No claim of novelty.*

**Lean-checked statement.** For N ≥ 2 and 1 ≤ k < N, take iid points (x_i, y_i) with X independent of Y, in
finite-dimensional real normed spaces (the joint distance is the maximum), with no distance ties almost surely
(true when both have densities and the spaces have positive dimension). Then both estimators are integrable and have
mean exactly zero. For fixed samples satisfying the cross-centre no-ties condition, both estimators average exactly
zero over all pairings.

**Not in Lean:** the converses (CONVERSE.md), the counterexamples and hand checks (PROOF.md sections 5 and 6), the
stronger per-point conditional statement in Theorem 1, the statement about joint densities of dependent data, tied
data and general metric spaces.

## Statements
`N = n + 1`, `1 ≤ k ≤ n`. `psi m` is the real part of Mathlib's `Complex.digamma m`. `ksg1` and `ksg2` are
equations (8) and (9) of the paper on one sample (`SB10/Defs.lean`). The sample law is
`Measure.pi fun _ : Fin (n+1) => μ.prod ν`.

| Name | Statement | File |
|---|---|---|
| `corollary2_first`, `corollary2_second` | `NoTiesCross x y` implies the sum of the estimator over all pairings is 0 | SB10/Shuffle.lean |
| `theorem1_first`, `theorem1_second` | no ties almost surely: the estimator is integrable with integral 0 | SB10/Independent.lean |
| `ae_noTies_of_nullSpheres` | if spheres have probability 0 for μ and for ν, there are no ties almost surely | SB10/NoTies.lean |
| `theorem1_densities` | μ and ν with densities: both integrable with mean 0 | SB10/NoTies.lean |
| `exists_noTiesCross` | the hypothesis of Corollary 2 can be satisfied for every N | SB10/NoTies.lean |

## Checks
- The printed axioms of the six final results are `propext`, `Classical.choice` and `Quot.sound` only. The sources
  contain no `sorry`, `admit`, `native_decide` or added axiom. Saved record: `check.log`.
- GPT 6.2 Sol (OpenAI) compared the statements and definitions with the arXiv preprint and found they match the scope
  above. It asked for wording and build-instruction fixes, made here; it did not rerun Lean or re-read the fixes.
- The Lean proof follows the ideas of PROOF.md by a slightly different route. It does not check PROOF.md line by line.

## Build
Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. From this folder:

    lake exe cache get
    lake build SB10
