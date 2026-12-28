# Joining a block versus joining a singleton in Λ-coalescent allelic partitions

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. No human has checked the proof. The inequality and the equality case are [proved in Lean](lean/README.md), but only AI models, no human, compared the Lean statements with the published question. Research coordinated by Theo Coates (Theo7c). See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Albuquerque, Macêdo and Ospina, *Allelic partitions of Λ-coalescents given the number of alleles: sufficiency and Gibbs rigidity*, [arXiv:2611.30994v2](https://arxiv.org/abs/2611.30994v2) (1 December 2026), Section 8 "Open problems". Its second question asks, in our paraphrase, whether P(n ∈ B | Π_{n−1} = π) ≥ |B| · P(n ∈ {j} | Π_{n−1} = π) holds for every Λ, every θ > 0, every n ≥ 3, every partition π of [n−1] with P(Π_{n−1} = π) > 0, every block B of π and every singleton block {j} ≠ B of π. The source notes that equality holds under the Ewens formula, and that its Theorem 4.1(b) is the case where B has two elements and all other blocks are singletons.

Here Π_n is the allelic partition of a sample of n genes under a Λ-coalescent (Λ a finite nonzero measure on [0,1]) with mutation rate θ, as defined in Section 2 of the source. The source also gives an example with two non-singleton blocks in which the ratio of joining probabilities is 3633/2554 < 3/2, so the inequality need not hold with {j} replaced by a larger block. The question is not in v1 of the paper (23 November 2026).

## What is claimed

**Yes.** For every finite nonzero Λ on [0,1], every θ > 0, every n ≥ 3, every partition π of [n−1] with P(Π_{n−1} = π) > 0, every block B of π and every singleton block {j} ≠ B:

P(n ∈ B | Π_{n−1} = π) ≥ |B| · P(n ∈ {j} | Π_{n−1} = π).

When B is itself a singleton (|B| = 1) the two sides are always equal, by exchangeability, so the content is the case |B| ≥ 2. For |B| ≥ 2, equality holds if and only if Λ is a multiple of δ_0 (Kingman's coalescent, where the Ewens formula gives equality).

The proof also gives a lemma that may be of separate use: given Π_{N−1} = π, θ · P(N ∈ B | π) ≥ |B| · h_{N−1} · P(N is a new allele | π) for every block B, where h_k = ∫(1−x)^k Λ(dx).

## What is not claimed

No reason is claimed for why the inequality fails when {j} is replaced by a larger block. The proof uses the singleton's mutation term and does not extend to that case. Nothing is claimed for Ξ-coalescents (simultaneous multiple mergers), for other mutation models, or for quantitative bounds beyond the inequality.

## How the proof goes

Both sides are written with the sampling recursion for the partition probabilities (Möhle 2006; Dong, Gnedin and Pitman; Proposition 2.2 of the source), which is cited and not proved here. The proof is by induction on n. Only three facts are used: the recursion, nonnegativity of its rates, and h_0 ≥ h_1 ≥ h_2 ≥ …. After the induction hypothesis is put into the recursion, a single negative term is left. The singleton's own mutation term covers it, by the lemma above, which is proved by a separate induction. See [proof.md](proof.md).

## Files

- [proof.md](proof.md): the proof, with labels.
- [lean/](lean/README.md): the Lean proof, what it covers and what it leaves out (it models the process by its order of events, shifts n by one, and does not include the by-product lemma above), and how to build it.
- `checks/`: exact and numerical checks, independent of the written argument. `exact.py` computes the partition probabilities exactly (rational arithmetic) from the recursion. `baseline.py` reproduces the source's 3633/2554, Ewens equality and the Bolthausen-Sznitman ratios for small n. `direct.py` is a second code path, a Markov chain on labelled lineages with no shared code, which matches the recursion on all 203 partitions of a 6-element set. `verify.py` checks the lemma, the theorem and both exact expansions used in the proof for n ≤ 11, for 8 measures Λ and 3 values of θ that were not used to find the proof. `search.py` and `search2.py` are floating-point searches for violations (748,000 cases for n ≤ 12 and 2,472,000 for n ≤ 15; none found). Outputs are the `out_*.txt` files (Python 3.12.5, NumPy 2.3.5; seeds are given on the command lines below).

## Run the checks again

Needs Python 3; the two searches also need NumPy. From the `checks` folder:

```
python baseline.py
python direct.py
python verify.py
python search.py 12 4000 1
python search2.py 15 4000 2
```

Compare the output with the matching `out_*.txt` file. The searches print their run time on the last line, which will differ.

## Background and credit

Albuquerque, Macêdo and Ospina (the question, the model set-up, the recursion as stated, Theorem 4.1(b) for |B| = 2, and the 3633/2554 example). Möhle (2006) and Dong, Gnedin and Pitman (math/0603745), the sampling recursion. Ewens and Kingman, the equality case. The source's end matter says its authors used an AI model to help with code and text; this is recorded as data and does not change anything here.

## Licence

To the extent the contributors hold licensable rights, the text here is licensed under CC BY 4.0 and the code under the Apache License 2.0. Third-party papers, quotations and citations are not relicensed; the source's question is paraphrased and cited, and no code from the source's repository is used. The work is in progress and has not been peer reviewed by humans. No novelty or priority is claimed, and the licences do not restrict the scientific ideas as such.
