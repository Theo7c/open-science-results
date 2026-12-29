# Zeros of the first column of U⁻¹ for Ξ-coalescents: Conjecture 4.2 of arXiv:1510.05631v2

Status: AI-written and AI-reviewed, not peer reviewed; no human has checked it. Same-family first review HOLDS (Claude Opus 5.6, commit 33641a3); different-family final review HOLDS (GPT-6.2 Sol, medium effort, commit 637acf4), followed by two different-family re-checks of the later text changes, both HOLD (rounds 1 and 2, commits 629f951 and 52d1cd1). Claims are labelled PROVED (written argument here), COMPUTED (exact arithmetic in `checks/verify.py`, output `checks/verify_output.txt`; claim (D) also in `checks/master_check_D.py`) or CITED. **No priority or novelty claim**: see section 7. Synthetic mathematical measures only; no genetic data of any kind.

## 0. Setting and result

CITED (Spence, Kamm & Song, arXiv v2, Lemma 2.5 and Sec. 4.1). Q is the n×n lower-triangular rate matrix of the block-counting process: Q_ij (j<i) is the total rate from i to j blocks, Q_ii = −λ_i, λ_1 = 0. When the λ_i are distinct, Q = U E U⁻¹ with E = diag(Q_ii) and U unit lower triangular. Write a_i = (U⁻¹)_{i1} and ψ_n = #{i ≤ n : a_i = 0}. 𝒳 is the set of Ξ with Q_{k,k−1} > 0 for all k. U_n is the top-left block of U_{n+1}, so a_i does not depend on n.

**The conjecture (paraphrased).** Spence, Kamm and Song conjecture (Conjecture 4.2 of arXiv v2; numbered Conjecture 1 in the indexed Genetics version) that for every Ξ in 𝒳 and every sample size n ≥ 3, the number of zeros ψ_n among the first n entries of the first column of U⁻¹ is at most ⌊(n−1)/2⌋ − 1.

**Main statement.**
- (A) PROVED. For every Ξ ∈ 𝒳 and n ≥ 4, ψ_n ≤ n − 4. So the conjecture holds for n = 3, 4, 5.
- (B) PROVED. If Λ(dx) = x² μ(dx), with μ ≠ 0 a finite measure on (0,1) symmetric under x → 1−x, then a_i = 0 for every odd i ≥ 5.
- (C) PROVED, given one finite exact computation (a₆ = 0). Let s = √((√241 − 14)/20) ≈ 0.27606 and Λ* = x²(δ_{1/2−s} + δ_{1/2+s}), i.e. atoms ≈ 0.22394 and 0.77606. Then Λ* ∈ 𝒳 and ψ_n ≥ ⌊(n−1)/2⌋ for every n ≥ 6. **So the conjecture fails for every n ≥ 6**, and holds exactly for n = 3, 4, 5. In particular ψ₆ = 2 (bound 1) and ψ₇ = 3 (bound 2).
- (D) PROVED, given exact evaluations at two points. The bound n − 4 in (A) is attained for n = 5, 6, 7, 8, 9. Whether it is attained for n ≥ 10 is not addressed.

## 1. Preliminaries

**Left eigenvectors.** Row i of U⁻¹, written v = (v_1,…,v_i), is the unique left eigenvector vQ = −λ_i v with v_i = 1, so a_i = v_1. Comparing column j < i:

  v_j = −(Σ_{k=j+1}^{i} v_k Q_kj)/(λ_i − λ_j).  (1)

**Row sums.** Q·1 = 0, so 0 = vQ1 = −λ_i Σ_j v_j. As λ_i > 0 for i ≥ 2, Σ_j v_j = 0.  (2)

**Monotone rates.** CITED (Lemma 4.7): λ_{k+1} − λ_k = (2/(k+1)) Q_{k+1,k}, which is > 0 on 𝒳. Also λ_2 = Q_21 > 0. So all λ_i are distinct and U exists.  (3)

## 2. Proof of (A)

a_1 = 1. For i = 2, (2) gives a_2 = −1. By (1) and (3), v_{i−1} = −Q_{i,i−1}/(λ_i − λ_{i−1}) = −i/2.

*i = 3.* v_3 = 1, v_2 = −3/2, so (2) gives **a_3 = 1/2**.

*i = 4.* v_4 = 1, v_3 = −2, so a_4 = 1 − v_2 with v_2 = (2Q_32 − Q_42)/(λ_4 − λ_2). Hence

  a_4 = (λ_4 − λ_2 + Q_42 − 2Q_32)/(λ_4 − λ_2).

For 4 blocks, let p be the rate at which one given pair merges and nothing else happens (λ_{4;2}), q the rate for one given triple (λ_{4;3}), and r the rate of {1,2},{3,4} merging simultaneously (λ_{4;2,2}). Then Q_43 = 6p and Q_42 = 4q + 3r. By sampling consistency, blocks 1, 2 merge and 3 stays separate in the 3-block process exactly when the 4-block process does one of: {12}{3}{4} (rate p), {124}{3} (rate q), {12}{34} (rate r). So Q_32 = 3(p+q+r). By (3), λ_4 − λ_2 = Q_43/2 + 2Q_32/3 = 3p + 2(p+q+r). The numerator is

  3p + 2(p+q+r) + 4q + 3r − 6(p+q+r) = −(p + r).

So **a_4 = −(λ_{4;2} + λ_{4;2,2})/(λ_4 − λ_2)**, and p = Q_43/6 > 0 gives a_4 < 0.

Thus a_1, a_2, a_3, a_4 ≠ 0 for every Ξ ∈ 𝒳, so ψ_n ≤ n − 4 for n ≥ 4 and ψ_3 = 0. The conjectured bound is 0, 0, 1 at n = 3, 4, 5. ∎

COMPUTED check: exact agreement for Kingman (−1/5), Bolthausen–Sznitman (−1/6), δ_{1/2} (−1/7), five random finite Λ, and five random finite Ξ with r > 0 (`checks/verify_output.txt` [2]).

## 3. Proof of (B)

Let Λ = z²μ(dz), |μ| = μ((0,1)) < ∞, y = 1 − z. An event with parameter z occurs at rate μ(dz) and each block joins it independently with probability z, so Q_{k,k−l+1} = ∫ C(k,l) z^l y^{k−l} dμ for l ≥ 2. All these are positive, so Λ ∈ 𝒳. On polynomials define

  (Gf)(x) = ∫ [ x f(yx + z) + (1−x) f(yx) − f(x) ] μ(dz).

(CITED for context: polynomial eigenfunctions of the Λ-Fleming–Viot generator are already given by Griffiths, arXiv:1207.1007. The symmetry argument below is not taken from there.)

**Step 1: G x^k = Σ_{j≤k} Q_kj x^j for k ≥ 1.** Expand x(yx+z)^k = Σ_l C(k,l) z^l y^{k−l} x^{k−l+1}. The l = 0 term y^k x^{k+1} cancels against (1−x)(yx)^k, leaving y^k x^k. Terms l ≥ 2 give Q_{k,k−l+1}. The coefficient of x^k is ∫(y^k + k z y^{k−1} − 1)dμ = −λ_k. (This is the standard moment duality with the Λ-Fleming–Viot process, but only this identity is used.)

Therefore, with v row i of U⁻¹, p_i(x) := Σ_k v_k x^k satisfies G p_i = −λ_i p_i. It is monic of degree i with p_i(0) = 0, and **a_i = p_i′(0)**. For i ≥ 2, p_i(1) = 0 by (2).

**Step 2: reflection.** Let (Rf)(x) = f(1−x). As 1 − (yx+z) = y(1−x) and 1 − yx = y(1−x) + z, GR = RG (for any μ). For i ≥ 2, Rp_i vanishes at 0, has degree i and leading coefficient (−1)^i, and is an eigenfunction for −λ_i. The eigenvalues of G on polynomials vanishing at 0 are the distinct −λ_k, so R p_i = (−1)^i p_i. For odd i ≥ 3, differentiating at 0 gives p_i′(1) = p_i′(0) = a_i.

**Step 3: an eigenfunctional.** Let N(f) = ½(f′(0) + f′(1)) − (f(1) − f(0)). Differentiating under the integral,

- (Gf)′(0) = ∫[f(z) − f(0) + y f′(0) − f′(0)]dμ,
- (Gf)′(1) = ∫[f(1) − f(y) + y f′(1) − f′(1)]dμ,
- (Gf)(0) = (Gf)(1) = 0.

So N(Gf) = ½∫(f(z) − f(1−z))dμ + ½|μ|(f(1) − f(0)) − ½(f′(0) + f′(1))∫z dμ. If μ is symmetric, the first integral is 0 and ∫z dμ = |μ|/2, giving

  **N(Gf) = −(|μ|/2) N(f).**

**Step 4.** Apply this to p_i: (λ_i − |μ|/2) N(p_i) = 0. Now λ_3 = ∫(1 − y³ − 3zy²)dμ = ∫(1 − 3y² + 2y³)dμ. The function 1 − 3y² + 2y³ and its reflection under y → 1−y add to 1, so λ_3 = |μ|/2. The λ_i are distinct, so N(p_i) = 0 for all i ≠ 3. For odd i ≥ 5, p_i(0) = p_i(1) = 0 and Step 2 give N(p_i) = a_i. Hence a_i = 0. ∎

This contains the paper's remark that δ_{1/2} has zeros at odd i ≥ 5 (μ = 4δ_{1/2}).

COMPUTED checks: four random symmetric three-component μ have zeros exactly at 5, 7, 9, 11 up to i = 11; an asymmetric two-atom control has none ([6]).

## 4. a₅ and a₆ in closed form

Let h_j = ∫(1−x)^j Λ(dx) for a finite measure Λ on [0,1], Λ ≠ cδ_1. COMPUTED (symbolic identities from (1), script-checked for total mass 1; both sides are invariant under scaling Λ) [3]:

- a_5 = (2h_3 − h_2) / (2(3h_2 + 4h_3)),
- a_6 = (2h_2h_3 + 4h_3² − 5h_2h_4 + h_3h_4 − 5h_4²) / ((4h_3 + 5h_4)(2h_1 + 3h_2 + 4h_3 + 5h_4)).

The denominators are positive. Let ν be the probability measure proportional to (1−x)²Λ(dx), written in the variable y = 1−x. Then a_5 = 0 ⇔ E_ν[y] = 1/2. Given that, with ρ = E_ν[y²], the numerator of a_6 is −½h_2²(10ρ² + 9ρ − 4), so for Λ-coalescents

  **a_5 = a_6 = 0 ⇔ E_ν[y] = 1/2 and E_ν[y²] = ρ₀ := (√241 − 9)/20 ≈ 0.32621.**

ρ₀ lies in (1/4, 1/2), the range of second moments allowed on [0,1] with mean 1/2, so such ν exist. This is an exact root in ℚ(√241), so no root isolation or interval step is needed.

## 5. Proof of (C)

For Λ*, μ = δ_{1/2−s} + δ_{1/2+s} is symmetric. s² = (√241 − 14)/20 ∈ (0, 1/4), as 14² < 241 < 19². So Λ* ∈ 𝒳 and (B) gives a_i = 0 for odd i ≥ 5. Here ν ∝ y²z²μ gives equal weight to y = ½ ± s, so E_ν[y] = 1/2 and E_ν[y²] = 1/4 + s² = ρ₀. By section 4, a_6 = 0. So for n ≥ 6, the zeros include 6 and all odd i in [5, n]:

  ψ_n ≥ (⌊(n−1)/2⌋ − 1) + 1 = ⌊(n−1)/2⌋ > ⌊(n−1)/2⌋ − 1.

With (A), ψ_6 = 2 and ψ_7 = 3 exactly. ∎

Hand-checkable form (first reviewer's independent route, COMPUTED): for two equal atoms at ½ ± √V, a_6(V) = (1−4V)(80V²+112V−9) / [(20V+13)(80V²+80V−41)]. Its only root in (0, 1/4) is V = (√241−14)/20 = s², and V = 0 gives 9/533 (δ_{1/2}).

COMPUTED, direct certificate that uses neither (B) nor section 4: running Lemma 2.5's recursion on Λ* in exact ℚ(√241) arithmetic gives a_5 = a_6 = a_7 = a_9 = a_11 = 0 exactly, and

- a_4 = (√241 − 37)/188 ≈ −0.114233,
- a_8 = (7344441 − 471177√241)/50890072 ≈ 5.857×10⁻⁴,
- a_10 ≈ −1.157×10⁻⁴ and a_12 ≈ 2.591×10⁻⁵, both nonzero (exact values in the output).

All Q_{k,k−1} > 0 for k ≤ 12 [4]. Both AI reviewers recomputed a_5 = a_6 = a_7 = 0 and the exact a_8 with their own code (see reviews/).

**A second, asymmetric example (n = 6 only).** Λ = w₁δ_{1/10} + w₂δ_{1/5} + δ_{7/10} with w₁ = (2695 − 150√241)/7983 ≈ 0.045894 and w₂ = (900√241 − 13509)/28384 ≈ 0.016303. COMPUTED exactly: both weights are positive, a_5 = a_6 = 0, a_7 ≈ 0.00173 ≠ 0 [5].

## 6. Proof of (D)

**Attainment.** n = 5: δ_{1/2}. n = 6, 7: section 5. For n = 8, 9, let V = (√241 − 14)/20 and, for t ∈ (V, 1/4), let ν_t have mass V/t split equally on ½ ± √t and mass 1 − V/t at ½. Put μ_t = ν_t/(y²z²), which is finite, positive and symmetric. Then E[y] = 1/2 and E[y²] = 1/4 + V = ρ₀ for every t, so a_5 = a_6 = a_7 = a_9 = 0 throughout. a_8(t) is continuous, being a rational expression whose denominators λ_i − λ_j never vanish. COMPUTED exactly [7]: a_8(14/100) ≈ 1.819×10⁻⁵ > 0 and a_8(15/100) ≈ −6.347×10⁻⁵ < 0. So a_8(t°) = 0 for some t° ∈ (0.14, 0.15), giving ψ_8 ≥ 4 and ψ_9 ≥ 5. Equality follows from (A). ∎

Independent exact re-evaluation (COMPUTED, `checks/master_check_D.py`, separate code written without reading `checks/lib.py` or `checks/verify.py`): in exact ℚ(√241, √d) arithmetic, a_5 = a_6 = a_7 = a_9 = 0 at t = 7/50 and t = 3/20, a_8 ∈ ℚ(√241) in both cases, and its exact signs are + and − respectively (`checks/master_check_D_output.txt`). Both AI reviewers also reproduced the two signs.

## 7. Gaps and limits

- Mathematical GAPs in (A)–(D): none known; both reviews found none. The a_6 formula (section 4) and the signs in [7] rest on exact computer algebra, not hand calculation.
- PRIORITY GAPS, unread and not used in any proof: Spence's 2019 thesis, the Genetics full text, and the TPB 2025 TMRCA paper. The Genetics and TPB full texts were blocked by a PMC reCAPTCHA; the thesis was blocked separately by an eScholarship bot check. None was retried. The indexed Genetics text numbers the statement Conjecture 1, with an equivalent bound since ψ_n is integer-valued (final reviewer). Möhle–Pitters 2014 Theorem 1.1 (read by the final reviewer) gives the nonzero first column for Bolthausen–Sznitman only. Bounded literature checks: the arXiv v2 paper (read in full), the titles of about 49 citing works and six abstracts (OpenAlex), Griffiths arXiv:1207.1007 (keyword scan), Bhaskar–Song arXiv:1309.5056 (keyword scan), Kukla–Pitters arXiv:1501.03963, and fresh web and arXiv searches by both reviewers; none resolves the conjecture. The conjecture is paraphrased from arXiv v2.
- Not settled: the maximum of ψ_n for n ≥ 10, and a_5, a_6 formulas for general Ξ.
- The conjecture's subsidiary suspicion that δ_{1/2} is the worst case in 𝒳 fails in the sense of ψ_n for n ≥ 6 whenever ψ_n^{δ_{1/2}} < ψ_n^{Λ*}; checked exactly for 6 ≤ n ≤ 9 only.
