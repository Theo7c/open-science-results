# The Lean proof

Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Written by AI (mainly Claude Opus 5.6). The definitions and statements are in [DHEQ/Defs.lean](DHEQ/Defs.lean), the final theorems in [DHEQ/Main.lean](DHEQ/Main.lean).

**What Lean settles and what it does not.** Lean checks that the theorems below follow from their definitions. Whether those definitions say the same as the published question was compared by AI models only, not by a human.

## Which theorem covers which claim

The claims are numbered as in the [result page](../README.md). Lean writes N = n − 1; every theorem is for all N ≥ 1. Model (A) has independent standard Gaussian payoff differences. Model (B) has independent Gaussian payoffs with any common mean a and any variance σ² > 0.

| Claim | Lean | Covered |
|---|---|---|
| 1. Sharp limit | `main` (`Part1`) | Yes, models (A) and (B) |
| 2. Two-sided bounds for all d ≥ 2, and the limit of ln E(n,d) / ln(d−1) | `main` (`Part2`) | Yes, models (A) and (B), with the stated upper constant; the lower constant is shown to exist, not computed |
| 3. Density at each fixed t, with its limit | `main` (`Part3`) | Yes, models (A) and (B). The bounds depend on t |
| 3. No bound uniform in t | `main_step7` (`Step7`) | Yes, models (A) and (B), with the value of the density as t → 0 |
| 4. Dirichlet(½,…,½) limit | `main` (`Part4`) | Yes, models (A) and (B), for every Borel subset of the open simplex. The Dirichlet law is written out by its density (`dirHalf`) |
| 5. Models (A) and (B) agree exactly | `models_agree` | Yes: the number of zeros, and of equilibria, in any Borel set has the same distribution, and any quantity that depends only on the zero set (or only on the equilibria) and is almost everywhere measurable in model (A) has the same expectation |

E(n,d) is defined as the expected number of elements of the actual set of zeros. No integral formula is assumed: the Kac-Rice step that the written proof cites is proved here. `equilibria_eq_image` shows that the equilibria are exactly the images of the zeros.

**Not covered by Lean:** the remark in Step 8 of the written proof about a general common covariance, the numerical checks and the comparison with the source's Table 1, and anything about novelty.

## Differences from the written proof

Lean proves the same theorem partly by another route. It proves the counting formula with an area formula instead of citing Kac-Rice (Step 0), replaces the local limit theorem and central limit theorem by integrals over a cube and dominated convergence (Step 5), and uses one splitting into unit cubes (Step 6). A density means a continuous, nonnegative function whose integral over every Borel subset of the orthant is the expected number of zeros there; such a density is unique.

## How it was checked

- **Build.** A clean rebuild on 28 December 2026 passed, and the kernel checker replayed all 25 modules in `DHEQ/`. The final theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The log, with the hash of each `.lean` file, is [clean-build.txt](clean-build.txt).
- **Statements.** Two AI models compared the statements and definitions with the written theorem. They did not read the Lean proofs or run Lean.
  - Claude Sonnet 5.6: matches, with notes, for `main` and `main_step7`. It asked for claim 5 as a final theorem. `models_agree` was added after that, so this check does not cover it.
  - Gemini Helium: matches, with notes that needed no change, for all the final theorems including `models_agree`.
- **Against the paper itself.** The two models above did not open the original arXiv paper; they used a summary of the source question that an AI model wrote from the arXiv text. Before release, two AI readers compared the paper (v3, Conjecture 2 and the remark on independence) directly with `Defs.lean` and `Main.lean`: Claude Opus 5.6, and a separate AI agent that handles publication (its model is not recorded). Both found that they match, with the density read at each fixed t. Neither rebuilt Lean.
- **Limits.** These are AI checks, not peer review. No human has checked the statements.

## Build it again

With Lean's `elan` installed, from this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which is several gigabytes.
