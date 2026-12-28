# The Lean proof

Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Written by AI (Claude models). The definitions and statements are in [LCOAL/Defs.lean](LCOAL/Defs.lean), the final theorem `LCOAL.lcoal_full` in [LCOAL/Main.lean](LCOAL/Main.lean).

**What Lean settles and what it does not.** Lean checks that the theorem follows from its definitions. Whether those definitions say the same as the published question was compared by AI models only, not by a human.

## What is proved

`lcoal_full : FullStatement` is the conjunction of four statements, for every finite measure Λ on [0,1] and every θ > 0. `Inequality` and `EqualityCase` also assume Λ ≠ 0 and the source's n ≥ 3.

| Statement | Says | Covers on the [result page](../README.md) |
|---|---|---|
| `IsLaw` | the allelic partition law, defined from the process, is a probability on the partitions of the sample | set-up |
| `Consistent` | forgetting the last gene turns the law for n + 1 genes into the law for n genes | set-up |
| `Inequality` | P(n ∈ B given Π_{n−1} = π) ≥ \|B\| · P(n ∈ {j} given Π_{n−1} = π), with every quantifier of the second question in Section 8 of [arXiv:2611.30994v2](https://arxiv.org/abs/2611.30994v2) | the main claim |
| `EqualityCase` | for \|B\| ≥ 2, equality holds exactly when Λ is a multiple of the point mass at 0 (Kingman's coalescent) | the equality claim |

**How to read the Lean statement.**
- **Order of events, not continuous time.** The process is modelled by its sequence of events: with b lineages, the next event is a given merger or a given mutation with probability its rate divided by the total rate. The allelic partition depends only on this order. The source argues the same way in its proof of Proposition 2.2.
- **Shifted n.** Lean's n is the source's n − 1: Lean conditions on a partition of the genes 0, …, n − 1 and adds gene n. So the source's n ≥ 3 is `2 ≤ n` in Lean. No case is lost or added by the shift.
- **Nothing cited is assumed.** The sampling recursion that the written proof cites (Proposition 2.2 of the source), exchangeability and consistency are proved in Lean from the process.

**Not covered by Lean:** the lemma that the written proof gives as a by-product, θ · P(N ∈ B | π) ≥ |B| · h_{N−1} · P(N is a new allele | π); the written proof's closing remarks on why the argument needs a singleton; the numerical checks; and anything about novelty.

## Differences from the written proof

- The Lemma and the Theorem follow the written proof step by step.
- The equality case for Kingman's coalescent is a direct induction through the same recursions, not the Ewens formula.
- For Λ a multiple of the point mass at 1, Lean shows that a class of size at least 2 with positive probability can still grow by one; strictness then comes from the Lemma, as in the general case.
- Turning the written proof into Lean found no gap or wrong step in its Lemma and Theorem. The steps that Lean does differently are not themselves checks of the written text.

## How it was checked

- **Build.** A clean rebuild of these files on 28 December 2026 passed, and the kernel checker replayed all 11 modules in `LCOAL/`. The final theorem uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no file contains `sorry`, `admit`, `native_decide` or a new axiom. The log, with the hash of each `.lean` file, is [clean-build.txt](clean-build.txt). Its warnings are about deprecated names and an unused section variable, not about the proof.
- **Statements.** Two AI models compared the definitions and statements with the arXiv paper itself (they read its TeX source). They did not read the Lean proofs or run Lean.
  - Claude Sonnet 5.6 (Anthropic, medium effort), the same company as the author: matches, with notes. Its notes (the by-product lemma is not in Lean; the shifted n) are stated above.
  - Gemini Helium (Google, medium effort), another company: matches, with notes that needed no change. It found every clause of the question covered, with no case lost or added by the shift and nothing vacuous. Its remarks: the subtraction in `rate` is only used with 2 ≤ m ≤ b, and the equality case has no instances at Lean's n = 2.
- **Definitions tested.** Before the proof was written, the same definitions in exact arithmetic gave the source's own ratio 3633/2554 for Λ = δ_{1/2}, θ = 1, and the four statements held for four measures and small n.
- **Limits.** No human has checked the statements. No search for earlier Lean versions was made beyond the search for earlier work on this page set ([prior art](../PRIOR-ART.md)); this is not claimed to be the first Lean proof.

## Build it again

With Lean's `elan` installed, from this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which is several gigabytes.
