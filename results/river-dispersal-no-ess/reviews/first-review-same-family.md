# Same-family first review (does not count as the different-family review)

Final reply of the reviewer, from the review session "RIVERESS first review".

*Public copy, lightly redacted: a near-verbatim quotation of the source and session housekeeping details are replaced by bracketed notes. The unredacted reply is kept in the private record. Nothing else changed.*

- Provider and model that ran: claudeAgent `claude-opus-5-6`, medium effort, read-only
- Commit reviewed: `8ee2ea5`
- Reply time (UTC): 2026-12-29T01:12:41.992Z

---

Rules: open-science-lab v1

# First review (same family): LIFE-RIVERESS-20261229 at 8ee2ea5

Reviewer: Claude Opus 5.6. This does not count as the different-family review.

| Item | Verdict |
|---|---|
| 1. Result | **HOLDS** |
| 2. Numerical test | **HOLDS** |
| 3. Explanation | **HOLDS** for long rivers; it does not extend to short ones |
| 4. Labels and wording | **HOLDS WITH FIXES** (wording only) |
| 5. Novelty | **Nothing found, not settled** (priority gaps remain) |

## 1. Result
I re-derived every step by hand and found no gap.

- **Lemmas 1, 2:** correct, including the boundary term −φ(0)²/2.
- **Lemma 4:** the identity and sign are right. dN/dD = G/δ, so G > 0 means slightly *faster* mutants invade. Formula (3) follows from N_δ(φ) = 0.
- **Lemma 5:** the upstream part holds: for x < x0, θ(x) ≤ θ(x0) ≤ P0(ℓ−x0) < P0(ℓ−x).
- **Lemma 6:** correct.
  - Since W ≤ 1/4 has mass m, ∫|t−s|W ≥ m². The river's ends can only raise this.
  - So the double integral is at least m³, with m ≥ a.
  - The negative term is at most ℓe^(−ℓ/δ)·δP0², which (4) bounds.
- **Lemma 7:** correct. At a touching point, δh″−h′ = ρz(ρz−λ) < 0, which rules out both an interior contact and one at x = 0. Contact at ℓ0 is impossible because θ(ℓ0) > 0.
- **Cited facts:** used within their hypotheses. The invasion argument works for any positive steady state, so uniqueness only gives v_D its meaning.

**(a) Residents exist and every D is covered.** From survey formula (2.6), L*(1) = 4π/(3√3) = 2.4184 < 400. At ℓ = 400 I computed d_low = 0.25000385 and d_high ≈ 64,683.
- The three cases cover every D strictly inside the interval.
- Case B's 0.049 is uniform up to d_high.
- For δ ≤ 1/2, G/∫φ² ≥ 1/(2δ) − 1, which tends to about 1 at d_low, so nothing degrades there. G itself tends to 0 only because θ does.

**(b) Invasion breaks global stability.** Lemma 3 is justified, and it proves more than it says: *no* solution with u₀ ≥ 0, u₀ ≢ 0 converges uniformly to (0, v_D).
- It uses the parabolic comparison principle, the strong maximum principle and Hopf's lemma, plus the principal eigenpair (Cantrell & Cosner 2003).
- Hypotheses: constant D > 0, bounded continuous 1−θ, and these Robin/Dirichlet ends. All are met.
- I checked the argument directly, not the book's theorem numbers.

**(c) Interval arithmetic.** `check.py` starts from exact integers and uses mpmath's outward-rounded intervals, with no ordinary float step. This relies on mpmath being correct. My separate exact-rational enclosures agree:

| Quantity | My value |
|---|---|
| Case B at δ = 30 | ≥ 0.0491235 |
| [1/2, 5] | A³ ≥ 4.893e-9, R ≤ 1.001e-31 |
| [5, 20] | A³ ≥ 4.334e-3, R ≤ 2.342e-5 |
| [20, 30] | A³ ≥ 0.025880, R ≤ 0.024143 (tightest, about 7% margin) |

**(d) No claims outside the range.** None at the exact endpoints, and none for rL/α < 400.

## 2. Independent numerical test
I used my own finite-volume Newton solver and a symmetric eigenvalue solver, with α = r = 1.

| ℓ | δ | Gradient dΛ/dD | Rate of d = 1.05 |
|---|---|---|---|
| 400 | 0.3 | +2.54 | 0.496 |
| 400 | 1 | +0.179 | 0.0084 |
| 400 | 10 | +1.01e-3 | −0.0066 |
| 400 | 30 | +7.64e-5 | **0.2146** |
| 400 | 60 | +1.31e-5 | 0.327 |
| 400 | 0.999·d_high | −1.54e-5 | 0.761 |
| 50 | 10 | +8.1e-4 | −0.0066 |
| 50 | 20 | −5.4e-4 | 0.138 |
| 50 | 30 | −9.1e-4 | **0.2147** |

- **Bounds:** at δ ≥ 30 the lowest rate was 0.2146, well above 0.049. The bounds on θ(0), P0 and G held at every converged point where they apply.
- **Convergence:** halving the grid changed the tabulated values I repeated (δ = 0.3, 1, 30, 60 and 0.999·d_high) by less than 0.1%. Direct differences of Λ matched the gradient formula to about 0.2% or better.
- **One failed run:** my first solve at ℓ = 400, D = 0.25066 went to a false solution, and I discarded it. A step-by-step solve then worked down to D = 0.251, giving G/∫φ² = 0.993 against a bound of 0.992.

## 3. Explanation
I located where the gradient changes sign at four neighbouring lengths. The scan is exploratory: 60 mutant rates, one grid.

| ℓ | Gradient zero at δ | Best mutant found |
|---|---|---|
| 10 | 3.03 | none invades |
| 20 | 6.01 | none invades |
| 50 | 14.06 | d ≈ 1.48, rate 0.075 |
| 100 | 25.96 | d ≈ 1.48, rate 0.201 |

Both mechanisms hold at ℓ = 50 and 100. At ℓ = 10 and 20 an uninvadable rate appears to exist, so the conjecture may be true for short rivers. The switch seems to lie between ℓ = 20 and 50. This supports the proof's own caveat.

## 4. Labels and wording
**(e) Label.** The range rL/α ≥ 400 is exactly what is proved. "Optimal dispersal" is loose, because nothing is optimised. I suggest:

> "Negative answer, for every rL/α ≥ 400, to the non-vacuous reading of Conjecture 3 (that some persistent dispersal rate D* makes (0, v_D*) globally stable against every d ≠ D*)."

"Full answer (no)" is honest only with the range and "intended statement" attached, as the file now has it. The vacuity caveat is stated, nothing implies a literal disproof, there is no novelty claim, and shorter rivers are left open.

**Source.** I read arXiv v2, Sec. 3.2, model (15). [Near-verbatim transcription of Conjecture 3 omitted.] It matches the campaign's quote.

**Smallest repairs (none affects the proof):**
1. Lemma 3: say "no solution with u₀ ≥ 0, u₀ ≢ 0 converges to (0, v)".
2. Section 6: "the invasion rate may tend to 0" applies only to mutants close to D. Numerically, d = 1.05 invades at about 0.75 near d_low.
3. Adopt the label above.
4. Cite the numerics in section 8 as COMPUTED, exploratory below ℓ = 400.
5. Optional: both invaders can be chosen to persist alone, so limiting d to persistent rates doesn't rescue the conjecture.

## 5. Novelty
I found no published proof or counterexample for this model.

- **Covered:** five web searches, Lam's publications page, and OpenCitations lists for Hao–Lam–Lou 2021 and two 2014 papers (Lou–Lutscher; Lam–Lou–Lutscher). I screened about 60 citing papers by title, mostly from 2023 on.
- **Credit as contrary expectation:** Lam–Lou–Lutscher 2014 says that with zero Dirichlet conditions an intermediate, evolutionarily stable dispersal rate "seems to evolve" [quotation shortened]. My short-river numerics fit that.
- **Unread priority gaps:**
  - Jin & Zhou 2026, "Evolutionarily stable strategy in advective patchy environments".
  - "Evolution of Dispersal in Open Advective Patchy Environments" (2025, 10.1111/sapm.70049), which cites Hao–Lam–Lou. **Add this one to the prior-art table.**
- **Limits:** one citation index refused the citing-works query and was not retried, so citation coverage is incomplete.

## Housekeeping
[Session housekeeping details omitted.]

**Next:** make the wording repairs, then the final different-family review.

Sources: [survey, arXiv v2](https://arxiv.org/pdf/2004.07978v2), [survey, journal PDF](https://ojs.lib.uwo.ca/index.php/mase/article/download/10644/8576), [Lam–Lou–Lutscher 2014](https://www.asc.ohio-state.edu/lam.184/paper/jbd2014.pdf), [Hao–Lam–Lou](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2020283), [Lam's publications](https://people.math.osu.edu/lam.184/publications.html), [Lou–Lutscher 2014](https://link.springer.com/article/10.1007/s00285-013-0730-2)
