# Results explained in plain English

The [ranked front page](../README.md) is a concise index; the individual pages below give exact statements, proofs, limitations and provenance. All eight entries are AI-written and AI-reviewed candidates, not human peer reviewed. Novelty is not established.

## 1. [Spin-S quantum XY inequalities](../results/spin-s-xy-ginibre-inequalities/README.md)

**Question:** Can established bounds on correlations in a quantum magnetic model be extended to higher spin values?
**Claim:** A one-site trace inequality implies correlation inequalities for every spin S and finite ferromagnetic XY system at positive temperature.
**Scope:** Finite systems only; spin one-half was already known. The main statements were checked in Lean.

## 2. [Equilibria in random games](../results/random-multistrategy-games-equilibria-growth/README.md)

**Question:** How many internal equilibrium points should a randomly sampled evolutionary game have as the number of players grows?
**Claim:** With the number of strategies n fixed, the expected count grows asymptotically like ((d−1)/2)^((n−1)/2), where d is the number of players.
**Scope:** Density convergence is pointwise, not uniform. The two-strategy case was known. The theorem has a Lean proof.

## 3. [Λ-coalescent joining inequality](../results/lambda-coalescent-singleton-joining-inequality/README.md)

**Question:** In a probabilistic ancestry model, how likely is a new sample to belong to an existing group of related samples instead of a singleton?
**Claim:** A block of size b is at least b times as likely to be joined as any given singleton; for b≥2, equality occurs only for Kingman's coalescent.
**Scope:** The inequality and equality case are checked in Lean. This concerns a mathematical probability model, not an empirical genetic claim.

## 4. [Dispersal in long rivers](../results/river-dispersal-no-ess/README.md)

**Question:** Is there a dispersal rate that a competing population cannot invade in a river with a lethal downstream boundary?
**Claim:** Under the particular mathematical model, if rL/α≥350, every persistent resident rate admits a competing rate that can invade.
**Scope:** Conditional on cited standard facts; shorter rivers remain open. This addresses a non-vacuous reading of the question, not the literal version. Written proof and computer checks; no Lean proof.

## 5. [Coalescent zero-count conjecture](../results/coalescent-first-column-zeros/README.md)

**Question:** Can a proposed bound on zero entries in a matrix arising from an ancestry model always hold?
**Claim:** The bound holds for sample sizes three to five, but explicit two-atom Λ-coalescents contradict it for every size six or more (in the stated positive pair-merger-rate class).
**Scope:** Both parts are checked in Lean, with merger rates in paintbox form. AI-written and AI-reviewed only.

## 6. [Mean-field neuron stationary laws](../results/mean-field-neuron-two-stationary-laws/README.md)

**Question:** What distributions persist in the long run in a stochastic mean-field model?
**Claim:** For θ>1 there are exactly two stationary laws with finite mean, one concentrated at zero and one nontrivial. Positive finite-mean starts converge to the nontrivial law.
**Scope:** This relies on a cited existence lemma, and says nothing about infinite-mean starts, finite networks, real neurons or medical interventions. Written proof, not Lean.

## 7. [Love numbers of Newtonian polytropes](../results/newtonian-polytrope-love-number-monotonicity/README.md)

**Question:** Does a star that is more concentrated towards its centre always deform less under a companion's tide, in this simple model?
**Claim:** For Newtonian polytropes with 0≤n<5, the tidal constant falls strictly as the index n rises, for every l≥2.
**Scope:** Not a new result: the trend was tabulated in 1955. We offer a short proof, which may already be in an unread older book. Nothing about relativistic, rotating or layered stars. Lean proves the comparison for given Lane–Emden solutions; their general existence is cited.

## 8. [Mutual-information estimators on independent data](../results/ksg-estimators-zero-mean-under-independence/README.md)

**Question:** A widely used method estimates how strongly two quantities are linked. Is its average exactly zero when they are unrelated?
**Claim:** Yes, for both versions of the estimator, when there are no distance ties.
**Scope:** Partial. The reverse direction holds only in stated forms and fails at some single settings. Nothing about one sample, tied data or general metric spaces. Lean checks the zero-average result, the converse when the average is zero at every sample size and neighbour number, and two settings where it fails; not the fixed-neighbour-number converses.

See [who checked what](../PROVENANCE.md) and the linked result pages for verification evidence.
