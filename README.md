<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
  <img src="assets/banner-light.svg" alt="Open science results. AI-run studies, checked where we can. The drawing shows a tossed cube whose real path leaves a tight bundle of simulated paths after the first bounce." width="100%">
</picture>

Studies of open questions in science and robotics, run by AI on ordinary computers and coordinated by [Theo Coates](https://github.com/Theo7c). They use public data, simulation and written proofs.

[**Plain-English summaries**](docs/OVERVIEW.md) · [Who checked what](PROVENANCE.md) · [Report a mistake](https://github.com/Theo7c/open-science-results/issues/new) · [Cite](CITATION.cff) · [Sister project: open maths results](https://github.com/Theo7c/open-maths-results)

> [!IMPORTANT]
> **No human expert has checked this work.** It is not peer reviewed, it may contain errors, and we do not claim that anything here is new.

## Results

Six results, plus a proof of one already-known trend (row 7) and one partial result (row 8). The order is our own AI-assisted judgement of how much each question matters if the result holds and is new (breadth, strength, difficulty, relevance). It is not an expert's assessment, and not a measure of how well a result has been checked. The first row is the one we would most like a physicist to check.

**WIP** in the Status column marks work in progress: an entry loses it once it passes our [clearance check](docs/WIP-CLEARANCE.md). Every entry is a candidate: “Full claim” means we claim to answer the whole cited question, and no human has confirmed it. “Full” under Lean means the named statements are checked by Lean; only AI compared them with the question. The Lean records are those saved when each result was added; nothing was rebuilt to make this table.

| # | Result | Source | Claim and key limits | Status | Lean and review |
| --: | :-- | :-- | :-- | :-- | :-- |
| 1 | [Spin-S quantum XY inequalities](results/spin-s-xy-ginibre-inequalities/README.md) | Pearce and Monroe, [J. Phys. A 12, L175 (1979)](https://doi.org/10.1088/0305-4470/12/7/005), last paragraph | Ginibre-type correlation inequalities for ferromagnetic spin-S quantum XY models, finite systems and positive temperature only. | Full claim; spin 1/2 known | Full for inequality (8) and the finite-system results ([record](results/spin-s-xy-ginibre-inequalities/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/spin-s-xy-ginibre-inequalities/PROVENANCE.md)) |
| 2 | [Equilibria in random games](results/random-multistrategy-games-equilibria-growth/README.md) | Duong and Han, [arXiv:1505.04676v3](https://arxiv.org/abs/1505.04676), Conjecture 2 | For fixed n strategies, expected internal equilibria grow like ((d−1)/2)^((n−1)/2) as d increases; the density converges point by point, not uniformly (Gaussian payoffs). | Full claim; n = 2 known | Full for the theorem ([record](results/random-multistrategy-games-equilibria-growth/lean/README.md))<br>AI only: Claude, then Gemini Helium (Google) ([record](results/random-multistrategy-games-equilibria-growth/PROVENANCE.md)) |
| 3 | [Λ-coalescent joining inequality](results/lambda-coalescent-singleton-joining-inequality/README.md) | Albuquerque, Macêdo and Ospina, [arXiv:2611.30994v2](https://arxiv.org/abs/2611.30994v2), Section 8, second open problem | Given an observed allelic partition with positive probability, a new gene joins a block B at least \|B\| times as readily as it joins a different singleton block; for \|B\|≥2, equality holds exactly for Kingman’s coalescent. | Full claim | Full: inequality and equality case ([record](results/lambda-coalescent-singleton-joining-inequality/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/lambda-coalescent-singleton-joining-inequality/PROVENANCE.md)) |
| 4 | [Dispersal in long rivers](results/river-dispersal-no-ess/README.md) | Lam, Liu and Lou, [arXiv:2004.07978v2](https://arxiv.org/abs/2004.07978), Section 3.2, Conjecture 3 | Long-river model (rL/α≥350): every persistent dispersal rate is invadable, conditional on cited facts; literal conjecture not disproved. | Scoped disproof (long rivers; non-vacuous reading only) · WIP | None (written proof with computer checks only)<br>AI only: Claude, then GPT Sol (OpenAI) ([original record](results/river-dispersal-no-ess/PROVENANCE.md)). [350 extension](results/river-dispersal-no-ess/LENGTH-350.md) checked by Astra and Claude |
| 5 | [Coalescent zero-count conjecture](results/coalescent-first-column-zeros/README.md) | Spence, Kamm and Song, [arXiv:1510.05631v2](https://arxiv.org/abs/1510.05631), Conjecture 4.2 | A coalescent zero-count conjecture fails for every n≥6 and holds for 3≤n≤5, assuming positive pair-merger rates. | Full claim (disproof for n ≥ 6; bound holds for 3≤n≤5) | Full: both parts of the claim; merger rates in paintbox form ([record](results/coalescent-first-column-zeros/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/coalescent-first-column-zeros/PROVENANCE.md)) |
| 6 | [Mean-field neuron stationary laws](results/mean-field-neuron-two-stationary-laws/README.md) | Altamirano, Cortez, Jonckheere and Leskelä, [arXiv:2108.06386v1](https://arxiv.org/abs/2108.06386), Remark 3.5 | For θ>1, exactly two finite-mean stationary laws; positive finite-mean starts converge to the nonzero law, conditional on an existence lemma. | Full claim (finite-mean starts) · WIP | None (written proof only)<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/mean-field-neuron-two-stationary-laws/PROVENANCE.md)) |
| 7 | [Love numbers of Newtonian polytropes](results/newtonian-polytrope-love-number-monotonicity/README.md) | Yip and Leung, [arXiv:1709.02469v1](https://arxiv.org/abs/1709.02469v1), section 7.4 (an observation, not a conjecture) | For any two regular Newtonian Lane–Emden solutions with finite first zeros and indices 0≤m<n<5, and every l≥2, the regular Radau solutions exist and k_l(n)<k_l(m), including uniform density (m=0). General Lane–Emden existence is cited; trend known since 1955. | Proof of a known trend; not a new result | For given Lane–Emden solutions ([record](results/newtonian-polytrope-love-number-monotonicity/lean/README.md)); their existence and the physics of the formula are cited<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/newtonian-polytrope-love-number-monotonicity/PROVENANCE.md)) |
| 8 | [Mutual-information estimators on independent data](results/ksg-estimators-zero-mean-under-independence/README.md) | Kraskov, Stögbauer and Grassberger, [arXiv:cond-mat/0305641](https://arxiv.org/abs/cond-mat/0305641), conjecture on the estimators under independence | For i.i.d. pairs in finite-dimensional normed spaces, both estimators have mean exactly zero under independence when the marginal distances from each point are a.s. distinct. If both marginals give zero mass to almost every sphere, zero mean of either at every N≥2, 1≤k<N implies independence. Both means can vanish under dependence at k=N−1 (a law with a density on ℝ²) and at N=3, k=1 (circle variables, arc distance). | Partial: scoped answer | All the row states ([record](results/ksg-estimators-zero-mean-under-independence/lean/README.md))<br>AI only: Claude, then GPT Sol (OpenAI) ([record](results/ksg-estimators-zero-mean-under-independence/REVIEWS.md)) |

Rows 1 to 6 claim an answer to the question asked, with the limits shown in each row; row 4 covers long rivers only. Row 7 is kept at the bottom because its conclusion was already known, and row 8 because it answers only part of its question. Each entry must first pass three checks:

1. a fresh AI reviewer has tried to break it,
2. a search for earlier answers has been completed, and
3. an AI model from a different company has reviewed it.

## Help check it

A mistake, a missed paper or a failed rerun are all useful. [Open an issue](https://github.com/Theo7c/open-science-results/issues/new) and quote the section. Each result's page says how to rerun it.

## Credit and licence

The studies are run and reviewed by AI models. Theo Coates ([Theo7c](https://github.com/Theo7c)) coordinated the work and does not claim to have written it by hand. Data and code shared by other researchers are credited in [NOTICE.md](NOTICE.md).

Where we hold the rights, original text is under CC BY 4.0 and original code under Apache 2.0. Other people's work keeps its own terms. See [LICENSE.md](LICENSE.md).
