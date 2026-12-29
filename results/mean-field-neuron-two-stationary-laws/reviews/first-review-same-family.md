# Same-family first review (does not count as the different-family review)

Final reply of the reviewer, from the review session "MFSTAT first review".

*Public copy, lightly redacted: material on a neighbouring model that is not part of this package, a near-verbatim quotation of the source and session housekeeping are replaced by bracketed notes, where present. Section numbers in the reply refer to the private record of the proof, which also contains that neighbouring model, so they can differ from the public PROOF.md. The unredacted reply is kept in the private record. Nothing else changed.*

- Provider and model that ran: claudeAgent `claude-opus-5-6`, medium effort, read-only
- Commit reviewed: `f76a074`

---

Rules: open-science-lab v1

**First review (same family, claude-opus-5-6) of LIFE-MFSTAT-20261229 at f76a074.** This does not count as the different-family review and does not make the result verified.

| Item | Verdict |
|---|---|
| Result | **HOLDS WITH FIXES** (one citation patch and wording; no mathematical error found) |
| Explanation | **HOLDS WITH FIXES** (one sentence in the campaign file overstates it) |
| Novelty | **HOLDS WITH FIXES** (nothing found that settles Remark 3.5; closest earlier work must be credited; two checks incomplete) |

## 1. Result
I read the arXiv v1 TeX source and checked every step by hand.

**Steps in PROOF.md's own numbering** (your brief numbers them slightly differently)
- **Scaling and model:** correct, including reset rate, jump rate κγE[Z] and θ = κ(1−e^(−γ)). The proof never needs κ to be an integer.
- **Lemma 1 (bounds):** correct.
  - The reset-sum identity gives E∫Z² < ∞ from a finite mean alone.
  - So m₂(s) is finite for almost every s > 0, and restarting there is legitimate. The localisation for E[Z₀²] = ∞ is right.
  - The upper bound, Lipschitz bound and lower bound are uniform in t after the restart.
- **Lemma 2 (survival and last reset):** correct. Survival after a reset at s is deterministic given the input, so the compensation formula applies.
- **Lemma 3 (Φ(a) = aT(a)):** strictly increasing from 1/p to ∞. Correct.
- **Lemma 4 (coupling):** the reset terms sum to exactly −γ(y−y′)². Correct.
- **Lemma 5 and part (ii):** correct, and the converse (the root really gives a stationary law) is included.
- **Lemmas 6 and 7:** the domination by S̄, passage to the limit, differentiation in σ and Fubini all hold. The kernel is strictly positive with finite mass. The text does not claim mass 1, only "after dividing by the total mass".
- **Proposition 8:** correct. At the limsup, β(0) = b⁺ ≥ β everywhere, so β is constant on the past and Lemma 6 forces Φ(1/b⁺) = κ. The liminf case is the same.
- **Part (iii):** W₁ convergence follows from Lemma 4.

**Do the citations cover finite-mean starts?** In substance yes, but not literally.
- [Source wording omitted] Theorem 3.2 is stated for a deterministic initial state with no moment condition. Its proof needs E[Z₀] < ∞ so that the mean map lands in continuous functions.
- That proof also writes −γE|Y−Y′|² without discussing finiteness. The solver's Lemma 4 repairs this.

**Recomputed with my own code.** I used Chebyshev collocation of the equation for u(λ,t) = E e^(−λZ) on [0,γ], which uses neither the renewal formula nor g.

| Case (γ, θ) | My a(T) | Solver's a* | u(γ), expected 1/θ |
|---|---|---|---|
| (1, 2) | 3.51976935 | 3.51976935 | 0.50000000 |
| (1, 1.1) | 0.21957802 | 0.21957802 | 0.90909091 |
| (20, 2) | 30.46022652 | 30.46022652 | 0.50000000 |
| (3, 4), new case | 26.40878019 | not run | 0.25000000 |

- **Starts:** point 0.05, point 5 and exponential reach the same limit in every case. A separate ODE evaluation gives Φ(a(T))/κ = 1 to 10 digits.
- **Trajectory, (1, 2), start 0.05:** a(5)/a* − 1 = −2.107e-3. The solver's finest value, corrected for its step error, is −2.154e-3. Its column is read one step early (t = 4.99), which accounts for the gap.
- **Heavy tail (Pareto 1.5, infinite variance):** deviation −2.79e-5 at t = 4.99, matching the solver's step-corrected −2.8e-5, then 5e-10 by t = 20.
- **Attack: search for a Hopf instability.** I computed the linearised spectrum at 40 points (γ = 0.2, 1, 3, 8; θ = 1.05 to 40; [some points were in a neighbouring model not in this package]). Every leading real part is negative. Two stiff points, (3, 40) and (8, 40), were under-resolved at first; on finer grids they give −273 and −693.

## 2. Does it answer the conjecture?
Yes, for every θ > 1 and every start with 0 < E[Z₀] < ∞.
- **"Exactly two stationary distributions":** proved among finite-mean laws. This is fair, because E[Z_t] is a rate in the equation, so an infinite-mean law does not define a solution.
- **"Reached only when Z₀ = 0":** covered both at finite times and as a weak limit along any subsequence. That is the strongest sensible reading.
- **"Approaches whenever E[Z₀] > 0":** proved in W₁, which is stronger than convergence in law. No second moment is needed, although the paper's Theorem 3.3 assumes one.
- **Not covered:** a convergence rate, infinite mean and the finite network. The solver says so.

## 3. Explanation
- The mechanism is what the proof actually uses: linear reset rate, explicit survival, positive kernel, maximum principle.
- **Overstatement:** the campaign file says 1/a "is" an average of its own past. That is exact only for limit functions as t → ∞. At finite time there is a correction: the solver's own log shows mean(b)/b = 1.2585 at t = 2 for (1, 2), start 0.05.
- [Material on a neighbouring model that is not part of this package removed.]

## 4. Labels
- PROVED is right for (i), (ii) and (iii), subject to fixes 1 and 2. I found no hidden GAP or DERIVED step. [Mention of a neighbouring result not in this package removed.]
- **Suggested outcome label:** "**full answer** (candidate; same-family first review passed; not verified): for all θ > 1, among laws and starts with finite mean".

## 5. Novelty
Fresh web and OpenAlex searches found nothing that resolves Remark 3.5. The closest works, which should be cited:
- **Robert–Touboul 1410.4072, Prop. 9:** already proves uniqueness of the nontrivial law for the linear rate, by a monotone fixed-point function. [Sentence on a neighbouring result not in this package removed.]
- **Löcherbach–Monmarché 2004.13353, Thm 2.12:** global W₁ attraction for the Robert–Touboul-type model, with a saturated linear rate and only in a restricted parameter region (2.8). This is the nearest competitor.
- **Fournier–Löcherbach 1410.3263, Thm 8 and Prop. 9:** exactly two invariant laws, with convergence only when λ = 0. They say they could not prove it for λ > 0. Their λ term pulls towards the mean, so it is a different model.
- **Cormier–Tanré–Veltz 1810.08562:** global only for small interaction, with the same style of renewal equation. **Cormier 2002.08649:** local stability only (abstract and search extracts).
- **Perthame–Rieutord–Salort 2503.09157:** global, but for inhibitory age-structured models.
- **Dou–He–Perthame–Salort 2612.25111 (15 Dec 2026):** comparison-principle convergence for the diffusive model. Different equation, but recent and similar in spirit.

**Incomplete:**
- OpenAlex reports one paper citing the source but returns an empty list, so that citer is unidentified.
- I saw only the catalogue entry for Drogoul–Veltz (J. Differential Equations 2021), not its theorem. [Remainder about a neighbouring result removed.]
- The Springer journal version was not tried.

## Minimal fixes
1. **PROOF.md §0:** after citing Theorem 3.2, add: "Its proof applies to random Z₀ with E[Z₀] < ∞: Y_t ≤ Z₀ + J_t gives a continuous mean by dominated convergence, and Lemma 4 gives the contraction estimate without a second moment." Note also that κ need not be an integer there.
2. [Material on a neighbouring model that is not part of this package removed.]
3. Credit the closest earlier work listed above. [Pointers to sections of the private record removed.]
4. **Campaign "Mechanism":** change to "every limit function of 1/a, in internal time, is a positive-weight average of its own past".
5. [Material on a neighbouring model that is not part of this package removed.]
6. **Optional:** note that the "T/8, T/4, T/2" columns are read one step early.

Fixes 1 and 2 need a short re-check; the rest are wording.

## Housekeeping
[Session housekeeping details removed.]
