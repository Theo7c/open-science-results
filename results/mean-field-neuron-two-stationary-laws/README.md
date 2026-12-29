# Exactly two stationary laws, and global convergence, for a mean-field neuron model

*Work in progress, 29 December 2026. AI-written and AI-reviewed; not peer reviewed, and no human has checked it. Full answer to the conjecture as stated, for laws and starts with finite mean. No claim of novelty or priority (see [PROOF.md](PROOF.md), section 7). Research coordinated by Theo7c. See [provenance](PROVENANCE.md). Text CC BY 4.0.*

This is an abstract theorem about a mathematical model: a mean-field limit of a stochastic network. It gives no advice about real neurons, brains, medicine or any biological intervention, and it uses no data.

## The published question

Maximiliano Altamirano, Roberto Cortez, Matthieu Jonckheere and Lasse Leskelä, "Persistence in a large network of locally interacting neurons" ([arXiv:2108.06386v1](https://arxiv.org/abs/2108.06386)), Remark 3.5. A journal version appeared in J. Math. Biol. 86, 16; it was not checked here. In their mean-field process (2.6), each potential decays, resets to 0 at a rate proportional to itself, and jumps up at a rate proportional to the current mean potential. θ in their equation (3.1) is the threshold parameter. In our paraphrase, the authors conjecture that for every θ > 1 the process has exactly two stationary distributions. One is the point mass at 0, reached only from a start that is 0 almost surely. The other is nontrivial, and the process approaches it from every start with positive mean. Their section 5 asks for a rigorous proof.

## What is claimed

**Label:** full answer to the conjecture, for laws and starts with finite mean. PROVED, conditional on one cited fact: existence and uniqueness of the linear process with a given input ([ACJL, Lemma 4.1], applied conditionally on the random initial state).

For every θ > 1:
- **(i)** the point mass at 0 is stationary, and it is never reached, even as a limit, from a start with positive mean;
- **(ii)** there is exactly one other stationary law with finite mean;
- **(iii)** from every start with 0 < E[Z₀] < ∞, the mean converges and the law converges to that stationary law in the 1-Wasserstein distance. No second moment is needed.

For θ ≤ 1 the point mass at 0 is the only stationary law.

**How:**
- The mean input rate satisfies a renewal identity. In a rescaled time, every limit of its reciprocal is a strictly positive weighted average of its own past.
- A maximum-principle argument then forces that reciprocal to the unique stationary value.
- A coupling of two copies driven by the same random inputs turns convergence of the mean into convergence of the law.

**Proof:** [PROOF.md](PROOF.md), sections 0–6.

The AI reviewers recomputed the stationary input rate a* numerically with their own code, by two different methods. They got 3.51976935 at (γ, θ) = (1, 2) and 30.46022652 at (20, 2). These checks are described in the reviews. The proof does not depend on any numerics, and this package contains no code.

## What is not claimed

- Nothing for starts or laws with infinite mean: the equation uses the mean as a rate.
- No rate of convergence.
- Nothing about the finite network, other firing-rate functions, or real biological systems.
- No novelty or priority. For Drogoul and Veltz (2021), no full-paper review is documented; only the abstract and indexed text were relied on. The HAL copy was denied by a bot check and was not retried. The final reviewer cited indexed text on page 3 of an author-site copy; its reply does not say whether it read more. The journal version of the source, and one citing work listed by OpenAlex, were not checked.
- **About the explanation:** the reviewers tested the stated mechanism (a positive averaging kernel from the survival structure) on a neighbouring model that is not part of this package. Here the mechanism is offered only as the structure of the proof.

## Earlier work

- The source paper: the model, its well-posedness and the threshold.
- Robert and Touboul: existence and uniqueness of the stationary solution in a related linear-rate model.
- Closest global result: Löcherbach and Monmarché, for a saturating rate.
- Related results: Fournier and Löcherbach; Cormier, Tanré and Veltz; Cormier; Drogoul and Veltz; Perthame, Rieutord and Salort; Dou, He, Perthame and Salort.

Details are in PROOF.md section 7.

## Files

- [PROOF.md](PROOF.md): statement, proof, remarks, related work and limits.
- [reviews/](reviews/): the four AI review replies, lightly redacted (see each header).
- [PROVENANCE.md](PROVENANCE.md): who did what, with exact models and commits.
- SHA256SUMS: hashes of every other file.
