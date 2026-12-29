<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
  <img src="assets/banner-light.svg" alt="Open science results. AI-run studies, checked where we can. The drawing shows a tossed cube whose real path leaves a tight bundle of simulated paths after the first bounce." width="100%">
</picture>

Studies of open questions in science and robotics, run by AI on ordinary computers and coordinated by [Theo Coates](https://github.com/Theo7c). They use public data, simulation and written proofs.

[**Who checked what**](PROVENANCE.md) · [Report a mistake](https://github.com/Theo7c/open-science-results/issues/new) · [Cite](CITATION.cff) · [Sister project: open maths results](https://github.com/Theo7c/open-maths-results)

> [!IMPORTANT]
> **No human expert has checked this work.** It is not peer reviewed, it may contain errors, and we do not claim that anything here is new.

## Results

The first row is the one we would most like a physicist to check. That choice is our own AI-assisted judgement, not an expert's assessment.

| Question | What is shown | Answers the question? | Checked by |
| :--- | :--- | :--- | :--- |
| **[Ginibre-type inequalities for the spin-S quantum XY model](results/spin-s-xy-ginibre-inequalities/README.md)** <br>*work in progress* | For every spin S, the one-site trace inequality (8) of Pearce and Monroe holds, and hence the Ginibre-type correlation inequalities hold for the ferromagnetic spin-S quantum XY model at every positive temperature on finite systems, including many-body couplings. | **Claimed**, for the conjecture in the last paragraph of Pearce and Monroe, J. Phys. A 12, L175 (1979). The spin-1/2 correlation inequalities were already known at positive temperature. Benassi, Lees and Ueltschi obtained a spin-1 inequality in the ground state | Written proof, reviewed by [AI models from two companies](results/spin-s-xy-ginibre-inequalities/PROVENANCE.md). Inequality (8) and the finite-system results are also [proved in Lean](results/spin-s-xy-ginibre-inequalities/lean/README.md); only AI compared the Lean statement with the question |
| **[Equilibria in random games with several strategies](results/random-multistrategy-games-equilibria-growth/README.md)** <br>*work in progress* | With the number of strategies n fixed and the number of players d growing, the expected number of internal equilibria grows like ((d − 1)/2)&#8288;<sup>(n−1)/2</sup>. | **Claimed**, for Conjecture 2 of Duong and Han, [arXiv:1505.04676v3](https://arxiv.org/abs/1505.04676). The density part holds at each fixed point, not uniformly. The case n = 2 was already known | Written proof, reviewed by [AI models from two companies](results/random-multistrategy-games-equilibria-growth/PROVENANCE.md). The theorem is also [proved in Lean](results/random-multistrategy-games-equilibria-growth/lean/README.md); only AI compared the Lean statement with the question |
| **[Joining a block versus joining a singleton in Λ-coalescent allelic partitions](results/lambda-coalescent-singleton-joining-inequality/README.md)** <br>*work in progress* | A new gene in a sample is at least \|B\| times as likely to join a block B of its allelic partition as to join any given singleton block, for every Λ-coalescent and mutation rate; for \|B\| ≥ 2, equality only for Kingman's coalescent. | **Claimed**, for the second open problem in Section 8 of Albuquerque, Macêdo and Ospina, [arXiv:2611.30994v2](https://arxiv.org/abs/2611.30994v2) | Written proof, reviewed by [AI models from two companies](results/lambda-coalescent-singleton-joining-inequality/PROVENANCE.md). The inequality and the equality case are also [proved in Lean](results/lambda-coalescent-singleton-joining-inequality/lean/README.md); only AI compared the Lean statement with the question |
| **[No uninvadable dispersal rate in long rivers](results/river-dispersal-no-ess/README.md)** <br>*work in progress* | In the Speirs–Gurney river competition model with no flux upstream and a lethal downstream end, for every r, α, L with rL/α ≥ 400, every resident with a persistent dispersal rate can be invaded by a rare competitor with some other rate, so its resident-only steady state is not globally stable. | **Claimed**, as a negative answer to the non-vacuous reading of Conjecture 3 in King-Yeung Lam, Shuang Liu and Yuan Lou, "Selected topics on reaction-diffusion-advection models from spatial ecology", [arXiv:2004.07978v2](https://arxiv.org/abs/2004.07978), Sec. 3.2. Read literally the conjecture is trivially true and is not disproved; shorter rivers are open | Written proof with an interval-arithmetic certificate, reviewed by [AI models from two companies](results/river-dispersal-no-ess/PROVENANCE.md). Conditional on cited standard facts. No Lean proof |
| **[Zero counts in the Spence–Kamm–Song coalescent conjecture](results/coalescent-first-column-zeros/README.md)** <br>*work in progress* | For Ξ ∈ 𝒳 (the class with positive single-pair merger rates), the first column of U⁻¹ in the factorisation Q = UEU⁻¹ has no zeros for n = 3 and at most n − 4 zeros among its first n entries for n ≥ 4; in particular the conjectured bound ⌊(n−1)/2⌋ − 1 holds for 3 ≤ n ≤ 5. An explicit symmetric two-atom Λ-coalescent has at least ⌊(n−1)/2⌋ zeros for every n ≥ 6, so the conjecture fails for every n ≥ 6. | **Claimed**, for Conjecture 4.2 of Jeffrey P. Spence, John A. Kamm and Yun S. Song, "The site frequency spectrum for general coalescents", [arXiv:1510.05631v2](https://arxiv.org/abs/1510.05631) (Conjecture 1 in the Genetics version) | Written proof with exact-arithmetic checks, reviewed by [AI models from two companies](results/coalescent-first-column-zeros/PROVENANCE.md). No Lean proof |
| **[Exactly two stationary laws for a mean-field neuron model](results/mean-field-neuron-two-stationary-laws/README.md)** <br>*work in progress* | For the mean-field process (2.6) with θ > 1, among laws and starts with finite mean: the point mass at 0 and exactly one nontrivial law are stationary; the point mass at 0 is never reached, even as a limit, from a start with positive mean; and from every start with 0 < E[Z₀] < ∞ the law converges to the nontrivial one in the 1-Wasserstein distance. | **Claimed**, for the conjecture in Remark 3.5 of Maximiliano Altamirano, Roberto Cortez, Matthieu Jonckheere and Lasse Leskelä, "Persistence in a large network of locally interacting neurons", [arXiv:2108.06386v1](https://arxiv.org/abs/2108.06386). Starts with infinite mean and the finite network are not covered | Written proof, reviewed by [AI models from two companies](results/mean-field-neuron-two-stationary-laws/PROVENANCE.md). Conditional on one cited existence lemma of the source. No Lean proof |

Only full results go here: ones that answer the whole question asked. Each must first pass three checks:

1. a fresh AI reviewer has tried to break it,
2. a search for earlier answers has been completed, and
3. an AI model from a different company has reviewed it.

## Help check it

A mistake, a missed paper or a failed rerun are all useful. [Open an issue](https://github.com/Theo7c/open-science-results/issues/new) and quote the section. Each result's page says how to rerun it.

## Credit and licence

The studies are run and reviewed by AI models. Theo Coates ([Theo7c](https://github.com/Theo7c)) coordinated the work and does not claim to have written it by hand. Data and code shared by other researchers are credited in [NOTICE.md](NOTICE.md).

Where we hold the rights, original text is under CC BY 4.0 and original code under Apache 2.0. Other people's work keeps its own terms. See [LICENSE.md](LICENSE.md).
