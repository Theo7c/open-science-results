# Same-family first review (does not count as the different-family review)

Final reply of the reviewer, from the review session "COALZERO first review".

*Public copy, lightly redacted: a near-verbatim quotation of the source, discussion of an optional side consequence not included in this package, and session housekeeping details are replaced by bracketed notes. The unredacted reply is kept in the private record. Nothing else changed.*

- Provider and model that ran: claudeAgent `claude-opus-5-6`, medium effort, read-only
- Commit reviewed: `33641a3`

---

Rules: open-science-lab v1

# First review of LIFE-COALZERO-20261229 at 33641a3
*Same family (claude-opus-5-6). This does not count as the different-family review and does not make the result verified.*

| | Verdict |
|---|---|
| Result | **HOLDS**: no mathematical error found in A–D |
| Explanation | **HOLDS**: tested on new cases |
| [Row removed: optional side consequence not in this package] | |
| Novelty | **HOLDS WITH FIXES**: nothing earlier found, priority still uncertain, one citation missing |

## 1. Is the conjecture really refuted? Yes, as worded in arXiv v2
I read the TeX source.
- **Quantifiers:** [source wording omitted] the statement is universal over Ξ and n, so one Ξ at one n is enough to refute it.
- **ψₙ:** [source wording omitted] a plain count of zero entries over the n entries of the first column.
- **𝒳:** only requires Q_{k,k−1} > 0 for all k. The paper says it contains every Λ except δ₁.
- **Normalisation:** the conjecture has none. Scaling Λ leaves U unchanged anyway. Λ* = x²(δ + δ) is finite and gives event rate 1 per atom, matching λ_{b,k} = ∫x^{k−2}(1−x)^{b−k}Λ(dx).
- **Λ* ∈ 𝒳 for every k:** both atoms lie strictly inside (0,1), so this is not just a finite check.

## 2. Result: recomputed with my own code
I used exact ℚ(√241) arithmetic, took U from the paper's Lemma 2.5, and asserted QU = UE exactly.

**Λ\*, up to n = 14:**
- a₁ to a₄ = 1, −1, 1/2, (√241−37)/188.
- a₅ = a₆ = a₇ = a₉ = a₁₁ = a₁₃ = 0 exactly.
- a₈ = (7344441 − 471177√241)/50890072 ≈ 5.857×10⁻⁴.
- a₁₀, a₁₂ and a₁₄ (≈ −7.42×10⁻⁶) are nonzero.
- ψ₆ = 2 (bound 1) and ψ₇ = 3 (bound 2).

**Scout's atoms:** with the exact weights, a₅ = a₆ = 0 and a₇ ≈ 0.0017303 ≠ 0.

**A: PROVED.** I re-derived it by hand.
- Q₄₃ = 6p, Q₄₂ = 4q+3r, Q₃₂ = 3(p+q+r), and λ₄−λ₂ = 3p+2(p+q+r).
- The numerator is −(p+r) < 0. It covers simultaneous mergers.

**B: PROVED.** I checked every step.
- GR = RG holds for any μ.
- Both boundary derivatives in step 3 are right. Symmetry is used exactly twice there: ∫f(z) = ∫f(1−z), and ∫z dμ = |μ|/2.
- λ₃ = |μ|/2, because 1−3y²+2y³ and its reflection sum to 1.
- Two symmetric measures the solver did not use, Beta(3,1) and Beta(4,2) shapes (μ = dx and μ = x(1−x)dx), have zeros exactly at 5, 7, 9, 11 up to 12.

**C: fully proved for all n ≥ 6.** B gives every odd zero, and a₆ does not depend on n, so no check at each n is needed.

**a₅ and a₆ formulas:** both match my separate symbolic derivation. A second route, using G on powers of w = x(1−x) for two equal atoms at ½ ± √V, gives:

a₆(V) = (1−4V)(80V²+112V−9) / [(20V+13)(80V²+80V−41)]

Its only root in (0, 1/4) is V = (√241−14)/20. At V = 0 it gives 9/533, matching δ_{1/2}.

**D: holds.** a₈ ≈ +1.819×10⁻⁵ at t = 0.14 and −6.347×10⁻⁵ at t = 0.15. The continuity argument is valid.

## 3. Explanation: neighbouring cases
- **Symmetric, s² = 1/13 (just off the root):** the odd zeros stay, and a₆ ≈ −1.23×10⁻⁴ is nonzero.
- **Atoms 0.3 and 0.7 with μ weights 1 and 1.01 (symmetry slightly broken):** every odd zero from 5 to 9 disappears (a₅ ≈ −1.99×10⁻⁴).

So symmetry produces the odd zeros, and one separate moment condition produces a₆ = 0. Symmetry is sufficient but not necessary for a₅ = a₆ = 0, as the scout's example shows.

## 4. [Section removed]
[This section reviewed an optional side consequence that is not part of this package.]

## 5. Novelty
**Searches:** four web searches, OpenAlex keyword searches, the titles of all 49 OpenAlex citers, seven citer records (six had abstracts) and one arXiv API query. The arXiv query returned mostly off-topic results, so it is weak evidence. I found no proof, counterexample or ψₙ bound.

**Missing citation:** Griffiths, arXiv:1207.1007v6, already gives polynomial eigenvectors for the Λ-Fleming–Viot generator, which is the framework used in B. My keyword scan found no symmetry or odd-zero result there; I did not read it in full.

**Still unread:**
- Spence's thesis. Its link appeared in one search result; I did not open it.
- The Genetics full text. PMC showed a reCAPTCHA page and the author-site PDF returned 404. I stopped at both.
- Möhle–Pitters 2014.
- The TPB 2025 TMRCA paper, which has no abstract in OpenAlex.

## Minimal fixes
1. [Fix concerning the optional side consequence removed; it is not in this package.]
2. **PROOF.md section 3.** Cite Griffiths (arXiv:1207.1007) for the polynomial eigenfunctions, and add it to the prior-art table.
3. **Optional.** Add the a₆(V) formula above to section 5. It makes a₆ = 0 checkable by hand from 80V²+112V−9 = 0.

The PROVED and COMPUTED labels are otherwise right, and no novelty is claimed.

## Suggested label
> **Full answer (candidate; same-family first review only, not verified):** Conjecture 4.2 as stated in arXiv:1510.05631v2 is true for n = 3, 4, 5 and false for every n ≥ 6. PROVED, with a₆ = 0 COMPUTED exactly. Priority uncertain: thesis, Genetics full text, Möhle–Pitters 2014 and TPB 2025 unread.

It is ready for the final different-family review once fixes 1 and 2 are in.

## Housekeeping
[Session housekeeping details removed.]
