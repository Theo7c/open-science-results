<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
  <img src="assets/banner-light.svg" alt="Open science results. AI-run studies, checked where we can. The drawing shows a tossed cube whose real path leaves a tight bundle of simulated paths after the first bounce." width="100%">
</picture>

Studies of open questions in science and robotics, run by AI on ordinary computers and coordinated by [Theo Coates](https://github.com/Theo7c). They use public data, simulation and written proofs.

[**Who checked what**](PROVENANCE.md) · [Report a mistake](https://github.com/Theo7c/open-science-results/issues/new) · [Cite](CITATION.cff) · [Sister project: open maths results](https://github.com/Theo7c/open-maths-results)

> [!IMPORTANT]
> **No human expert has checked this work.** It is not peer reviewed, it may contain errors, and we do not claim that anything here is new.

## Results

Six results. The order is our own AI-assisted judgement of how much each question matters if the result holds and is new (breadth, strength, difficulty, relevance). It is not an expert's assessment, and not a measure of how well a result has been checked. The first row is the one we would most like a physicist to check.

Every entry is a candidate: “Full claim” means we claim to answer the whole cited question, and no human has confirmed it. “Full” under Lean means the named statements are checked by Lean; only AI compared them with the question. The Lean records are those saved when each result was added; nothing was rebuilt to make this table.

| # | Result | Source | What is shown, and limits | Status | Lean and review |
| --: | :-- | :-- | :-- | :-- | :-- |
| 1 | **[Ginibre-type inequalities for the spin-S quantum XY model](results/spin-s-xy-ginibre-inequalities/README.md)** <br>*work in progress* | Pearce and Monroe, [J. Phys. A 12, L175 (1979)](https://doi.org/10.1088/0305-4470/12/7/005), last paragraph | For every spin S, the one-site trace inequality (8) of Pearce and Monroe holds, and hence the Ginibre-type correlation inequalities hold for the ferromagnetic spin-S quantum XY model at every positive temperature on finite systems, including many-body couplings.<br>*Finite systems only; nothing about infinite systems or phase transitions. Spin 1/2 was already known; Benassi, Lees and Ueltschi had a spin-1 ground-state inequality.* | Full claim; spin 1/2 known | Full for inequality (8) and the finite-system results ([record](results/spin-s-xy-ginibre-inequalities/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/spin-s-xy-ginibre-inequalities/PROVENANCE.md)) |
| 2 | **[Equilibria in random games with several strategies](results/random-multistrategy-games-equilibria-growth/README.md)** <br>*work in progress* | Duong and Han, [arXiv:1505.04676v3](https://arxiv.org/abs/1505.04676), Conjecture 2 | With the number of strategies n fixed and the number of players d growing, the expected number of internal equilibria grows like ((d − 1)/2)&#8288;<sup>(n−1)/2</sup>.<br>*The density part holds at each fixed point, not uniformly. n = 2 was already known.* | Full claim; n = 2 known | Full for the theorem ([record](results/random-multistrategy-games-equilibria-growth/lean/README.md))<br>AI only: Claude, then Gemini Helium (Google) ([record](results/random-multistrategy-games-equilibria-growth/PROVENANCE.md)) |
| 3 | **[Joining a block versus joining a singleton in Λ-coalescent allelic partitions](results/lambda-coalescent-singleton-joining-inequality/README.md)** <br>*work in progress* | Albuquerque, Macêdo and Ospina, [arXiv:2611.30994v2](https://arxiv.org/abs/2611.30994v2), Section 8, second open problem | A new gene in a sample is at least \|B\| times as likely to join a block B of its allelic partition as to join any given singleton block, for every Λ-coalescent and mutation rate; for \|B\| ≥ 2, equality only for Kingman's coalescent. | Full claim | Full: inequality and equality case ([record](results/lambda-coalescent-singleton-joining-inequality/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/lambda-coalescent-singleton-joining-inequality/PROVENANCE.md)) |
| 4 | **[No uninvadable dispersal rate in long rivers](results/river-dispersal-no-ess/README.md)** <br>*work in progress* | Lam, Liu and Lou, [arXiv:2004.07978v2](https://arxiv.org/abs/2004.07978), Section 3.2, Conjecture 3 | In the Speirs–Gurney river competition model with no flux upstream and a lethal downstream end, for every r, α, L with rL/α ≥ 400, every resident with a persistent dispersal rate can be invaded by a rare competitor with some other rate, so its resident-only steady state is not globally stable.<br>*Read literally the conjecture is trivially true and is not disproved; shorter rivers are open. Conditional on cited standard facts.* | Scoped disproof (long rivers; non-vacuous reading only) | None (written proof with computer checks only)<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/river-dispersal-no-ess/PROVENANCE.md)) |
| 5 | **[Zero counts in the Spence–Kamm–Song coalescent conjecture](results/coalescent-first-column-zeros/README.md)** <br>*work in progress* | Spence, Kamm and Song, [arXiv:1510.05631v2](https://arxiv.org/abs/1510.05631), Conjecture 4.2 | For Ξ ∈ 𝒳 (the class with positive single-pair merger rates), the first column of U⁻¹ in the factorisation Q = UEU⁻¹ has no zeros for n = 3 and at most n − 4 zeros among its first n entries for n ≥ 4; in particular the conjectured bound ⌊(n−1)/2⌋ − 1 holds for 3 ≤ n ≤ 5. An explicit symmetric two-atom Λ-coalescent has at least ⌊(n−1)/2⌋ zeros for every n ≥ 6, so the conjecture fails for every n ≥ 6. | Full claim (disproof for n ≥ 6; bound holds for n ≤ 5) | None (written proof with computer checks only)<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/coalescent-first-column-zeros/PROVENANCE.md)) |
| 6 | **[Exactly two stationary laws for a mean-field neuron model](results/mean-field-neuron-two-stationary-laws/README.md)** <br>*work in progress* | Altamirano, Cortez, Jonckheere and Leskelä, [arXiv:2108.06386v1](https://arxiv.org/abs/2108.06386), Remark 3.5 | For the mean-field process (2.6) with θ > 1, among laws and starts with finite mean: the point mass at 0 and exactly one nontrivial law are stationary; the point mass at 0 is never reached, even as a limit, from a start with positive mean; and from every start with 0 < E[Z₀] < ∞ the law converges to the nontrivial one in the 1-Wasserstein distance.<br>*Starts with infinite mean and the finite network are not covered. Conditional on one cited existence lemma of the source.* | Full claim (finite-mean starts) | None (written proof only)<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/mean-field-neuron-two-stationary-laws/PROVENANCE.md)) |

Only full results go here: ones that answer the whole question asked. Each must first pass three checks:

1. a fresh AI reviewer has tried to break it,
2. a search for earlier answers has been completed, and
3. an AI model from a different company has reviewed it.

## Help check it

A mistake, a missed paper or a failed rerun are all useful. [Open an issue](https://github.com/Theo7c/open-science-results/issues/new) and quote the section. Each result's page says how to rerun it.

## Credit and licence

The studies are run and reviewed by AI models. Theo Coates ([Theo7c](https://github.com/Theo7c)) coordinated the work and does not claim to have written it by hand. Data and code shared by other researchers are credited in [NOTICE.md](NOTICE.md).

Where we hold the rights, original text is under CC BY 4.0 and original code under Apache 2.0. Other people's work keeps its own terms. See [LICENSE.md](LICENSE.md).
