# The Spence–Kamm–Song zero-count conjecture for Ξ-coalescents: true for 3 ≤ n ≤ 5, false for every n ≥ 6

*30 December 2026. AI-written and AI-reviewed; not peer reviewed, and no human has checked it. Full answer to the conjecture as stated in arXiv v2. No claim of novelty or priority (see the priority disclosure in [PROOF.md](PROOF.md), section 7). Research coordinated by Theo7c. See [provenance](PROVENANCE.md). Text CC BY 4.0, code Apache 2.0.*

This is an abstract theorem about a mathematical model (coalescent processes). It uses synthetic mathematical measures only. It uses no genetic data and says nothing about any real population.

## The published question

Jeffrey P. Spence, John A. Kamm and Yun S. Song, "The site frequency spectrum for general coalescents" ([arXiv:1510.05631v2](https://arxiv.org/abs/1510.05631), Sec. 4.1, Conjecture 4.2; journal version Genetics 202(4):1549–1561, 2016, where the indexed text numbers it Conjecture 1). For a Ξ-coalescent, the rate matrix Q of the block-counting process on n blocks factors as Q = U E U⁻¹ (their Lemma 2.5). The authors conjecture, in our paraphrase, that for every Ξ in their class 𝒳 (all Ξ whose pairwise-merger rates Q_{k,k−1} are positive) and every n ≥ 3, the first column of U⁻¹ has at most ⌊(n−1)/2⌋ − 1 zero entries.

## What is claimed

**Label:** full answer. The conjecture holds for n = 3, 4, 5 and fails for every n ≥ 6.

- **(A) PROVED.** For every Ξ in 𝒳, the first four entries of the first column are nonzero (a₃ = 1/2 and a₄ < 0 by an explicit formula). So ψ₃ = 0, and at most n − 4 of the first n entries vanish for every n ≥ 4. This gives the conjecture for n = 3, 4, 5.
- **(B) PROVED.** If Λ(dx) = x²μ(dx) for a nonzero finite measure μ on (0,1) symmetric under x → 1 − x, every odd entry from the fifth on is zero.
- **(C) PROVED, given one exact finite computation (a₆ = 0).** For the two-atom measure Λ* = x²(δ_{1/2−s} + δ_{1/2+s}) with s² = (√241 − 14)/20, the zero count is at least ⌊(n−1)/2⌋ for every n ≥ 6, one more than the conjectured bound. For n = 6 and 7 the count is exactly 2 and 3.
- **(D) PROVED, given two exact sign evaluations.** The bound n − 4 from (A) is attained for n = 5, …, 9. The signs were computed exactly twice, with separate code.
- **Checks:** [checks/verify.py](checks/verify.py) with output [checks/verify_output.txt](checks/verify_output.txt) (exact rational and ℚ(√241) arithmetic; Python 3.12.5, sympy 1.14.0; random spot checks use a fixed seed, and no claim depends on them). Separate exact check of (D): [checks/master_check_D.py](checks/master_check_D.py) with output [checks/master_check_D_output.txt](checks/master_check_D_output.txt) (Python standard library only).

The exact certificate covers what it says: exact zeros and nonzero values of a finite number of entries, and exact signs at two points. Everything for general n rests on the written proofs (B) and (C).

## Lean

The bound for 3 ≤ n ≤ 5, the failure for every n ≥ 6 and claims (A) to (D) are checked by Lean, with only the standard axioms. Merger rates are defined in paintbox form; their equality with Schweinsberg's summation formula was checked outside Lean. Not everything in PROOF.md is formalised: see [lean/README.md](lean/README.md).

## What is not claimed

- Nothing about the largest possible zero count for n ≥ 10, or about closed forms of a₅ and a₆ for general Ξ.
- Nothing about real genetic data or demographic inference.
- No novelty or priority. Three relevant full texts were not read because access was blocked: the Genetics article and a 2025 Theoretical Population Biology paper (PMC reCAPTCHA) and Spence's 2019 thesis (eScholarship bot check). None was retried. They are listed in PROOF.md section 7.

## Earlier work and credits

- Spence, Kamm and Song: the model setting, Lemma 2.5, the class 𝒳, the conjecture, and the observation that δ_{1/2} has zeros at odd positions from 5.
- Griffiths (arXiv:1207.1007): polynomial eigenfunctions of the Λ-Fleming–Viot generator, the framework behind (B). The symmetry argument here is not taken from there.
- Möhle and Pitters (2014): the nonzero first column for the Bolthausen–Sznitman coalescent.
- The asymmetric three-atom example in PROOF.md section 5 started from a floating-point example found by an AI scout; the exact weights were worked out here.

## Files

- [PROOF.md](PROOF.md): statement, proofs, exact checks, limits, priority disclosure.
- [checks/](checks/): exact-arithmetic scripts and their raw output.
- [lean/](lean/): Lean proofs, statements and build record.
- [reviews/](reviews/): the five AI review replies, lightly redacted (see each header).
- [PROVENANCE.md](PROVENANCE.md): who did what, with exact models and commits.
- SHA256SUMS: hashes of every other file.
