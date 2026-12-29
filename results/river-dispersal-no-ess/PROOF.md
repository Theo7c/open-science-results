# RIVERESS: no uninvadable persistent dispersal rate in long rivers

Paper only. Claims are labelled PROVED, CITED or COMPUTED. AI-written and AI-reviewed; not peer reviewed. The theorem is PROVED conditional on cited standard facts: the persistence interval and uniqueness of v_D (Speirs–Gurney, via the survey Sec. 2.2), the principal-eigenvalue variational formula, and the parabolic comparison and strong maximum principles. Reviews (29 Dec 2026): same-family first review HOLDS (Opus 5.6); different-family final review HOLDS (codex gpt-6.2-sol, medium) and its re-check HOLDS (low). This status line was updated afterwards at the publishing agent's request and has not been re-checked. Separately, the conjecture sentence in section 1 was later paraphrased; no mathematics changed.

The ranges and reviews below refer to the original result. A [separate supplement](LENGTH-350.md) extends the sufficient length to 350.

## 1. Statement

**Model** (Speirs-Gurney competition model; Lam, Liu & Lou survey, eq. (3.9)): on 0 < x < L,

    u_t = d u_xx - α u_x + u(r - u - v),   v_t = D v_xx - α v_x + v(r - u - v),
    d u_x - α u = D v_x - α v = 0 at x = 0,   u = v = 0 at x = L,      r, α, L > 0 constant.

CITED (survey Sec. 2.2, from Speirs & Gurney): with L* = inf_d L*(d), if L > L* there are 0 < d_low < d_high < ∞ such that a positive steady state v_D of the single-species equation exists exactly for D in (d_low, d_high), and it is then unique.

**Conjecture 3 (paraphrased; King-Yeung Lam, Shuang Liu and Yuan Lou, "Selected topics on reaction-diffusion-advection models from spatial ecology", Sec. 3.2):** the authors propose that one positive resident rate D*(α) can be chosen so that, for every competitor rate d other than D*(α), the semi-trivial equilibrium (0, v*) of (3.9) is globally stable, provided that equilibrium exists. (Journal numbering; arXiv 2004.07978v2, Sec. 3.2, states it for model (15).)

**Literal vacuity.** Because of "whenever it exists", any D >= d_high (or D <= d_low) satisfies the sentence with nothing to check: (0, v_D) does not exist. This holds even if D(α) must not depend on L: D = α²/4r never allows persistence, for any L (survey (2.6)). The literal sentence is therefore trivially true and is NOT disproved here.

**Intended statement (I).** For given r, α, L with L > L*, there is D* in (d_low, d_high) such that (0, v_{D*}) is globally stable for every d ≠ D*.

**Target theorem.** If ℓ := rL/α >= ℓ_1 for an explicit ℓ_1, then for EVERY D in (d_low, d_high) there is d ≠ D for which a rare u has a positive invasion rate into (0, v_D). So (I) is false for those rivers.

## 2. What would kill it (fixed before the write-up)

- K1: the selection gradient G is <= 0 for some δ = Dr/α² in [1/2, 30] at large ℓ.
- K2: the half-line resident is not strictly increasing, or has no uniform positive lower bound (or whatever replaces this lemma fails).
- K3: the slope bound |θ'| <= P(δ) near the mouth fails, or the sine-test bound is not positive for all δ >= 30.
- K4: some D near d_low or d_high escapes both cases.

## 3. Set-up

**Units.** x → (r/α)x, t → rt, densities divided by r. Then α = r = 1, the river is (0, ℓ) with ℓ = rL/α, and a dispersal rate d becomes dr/α². Write δ for the resident's rate, D for the mutant's rate, θ for the resident:

    δθ'' - θ' + θ(1-θ) = 0 on (0,ℓ),   δθ'(0) = θ(0),   θ(ℓ) = 0,   θ > 0 on [0,ℓ).           (1)

Put g = θ(1-θ), J = θ - δθ', P0 = -θ'(ℓ).

**Lemma 1 (PROVED).** (i) 0 < θ < 1 on [0,ℓ), so 0 <= g <= 1/4 and g > 0 on [0,ℓ). (ii) J(0) = 0, J' = g, so J > 0 on (0,ℓ] and J is increasing. (iii) There is x0 in (0,ℓ) with θ' > 0 on [0,x0) and θ' < 0 on (x0,ℓ].
*Proof.* (i) θ(0) > 0, since θ(0) = 0 would give θ'(0) = 0 and θ ≡ 0. Then θ'(0) = θ(0)/δ > 0, so a maximum is interior. There θ' = 0 and θ'' <= 0, so θ(1-θ) = -δθ'' >= 0 and θ <= 1. If θ = 1 there, ODE uniqueness gives θ ≡ 1, against θ(ℓ) = 0. (ii) J' = θ' - δθ'' = g. (iii) At any zero of θ' in [0,ℓ), θ'' = -g/δ < 0, so θ' can only cross zero downwards and does so at most once; it does so once because θ'(0) > 0 and θ(ℓ) = 0 < θ(0). At ℓ, θ'(ℓ) ≠ 0 by ODE uniqueness. ∎

**Lemma 2 (invasion rate, PROVED given the standard variational formula, CITED Cantrell & Cosner 2003).** The growth rate Λ(D) of a rare mutant is the principal eigenvalue of Dψ'' - ψ' + (1-θ)ψ = Λψ, Dψ'(0) = ψ(0), ψ(ℓ) = 0. With ψ = e^{x/2D}φ the problem is self-adjoint (Dφ'(0) = φ(0)/2) and

    Λ(D) = max over φ in H¹(0,ℓ), φ(ℓ) = 0, φ ≠ 0, of N_D(φ)/∫φ²,
    N_D(φ) = -D∫φ'² - (1/4D)∫φ² + ∫(1-θ)φ² - φ(0)²/2.                                        (2)

So one test function with N_D(φ) > 0 proves Λ(D) > 0.

**Lemma 3 (PROVED). If Λ(D) > 0, then (0, v) is not globally stable; in fact no solution with u0 >= 0, u0 ≢ 0 (and v0 >= 0) converges uniformly to (0, v).**
*Proof.* Let v be the resident θ, ψ > 0 the principal eigenfunction, and start from u0 = ψ, v0 = θ. By the strong maximum principle and Hopf's lemma u(·,t) stays positive and dominates a positive multiple of ψ at each time. The same argument applies to any start with u0 >= 0, u0 ≢ 0, since u becomes positive at once and then dominates a multiple of ψ. If (u, v)(t) → (0, θ) uniformly, take η in (0, Λ(D)); from some T on, u + v <= θ + η, so u_t >= Du_xx - u_x + (1-θ-η)u. Comparison with cψe^{(Λ(D)-η)(t-T)}, c > 0 small, shows u is unbounded, a contradiction. ∎
Only this direction is used. The mutant need not be able to persist alone.

**Lemma 4 (selection gradient, PROVED; the general formula is Lou & Zhou 2015, Lemma 3.1).** Let G = ∫_0^ℓ e^{-x/δ}θ'J dx. If G > 0, every D slightly larger than δ has Λ(D) > 0. Moreover, with φ = e^{-x/2δ}θ,

    G = (1/2δ)∫φ² + φ(0)²/2 - ∫(1-θ)φ².                                                      (3)

*Proof.* φ is the eigenfunction for D = δ and Λ(δ) = 0, so N_δ(φ) = 0. Keep φ fixed and vary D: d/dD N_D(φ) at D = δ is (1/4δ²)∫φ² - ∫φ'². Since φ' + φ/2δ = e^{-x/2δ}θ' and φ/2δ - φ' = e^{-x/2δ}J/δ, the product gives φ²/4δ² - φ'² = e^{-x/δ}θ'J/δ. So the derivative is G/δ, and G > 0 makes N_D(φ) > 0 for D slightly above δ. Eliminating ∫φ'² with N_δ(φ) = 0 gives (3). ∎

**Lemma 5 (slope at the mouth, PROVED).** |θ'| <= P0 on [x0,ℓ], and

    δP0²/2 <= P0 + 1/6,   hence   P0 <= P(δ) := (1 + √(1+δ/3))/δ,                              (4)

and θ(x) <= P0(ℓ-x) on all of [0,ℓ].
*Proof.* On [x0,ℓ] put p = -θ' >= 0. Then δp' = p + g >= 0, so p is increasing and p <= P0. Multiply (1) by θ' and integrate over [x0,ℓ], with M = θ(x0) < 1: δP0²/2 = ∫p² dx + ∫_0^M s(1-s)ds. Here ∫p² dx <= P0∫p dx = P0M <= P0, and the last integral is at most 1/6. Solving the quadratic gives (4). For x >= x0, θ(x) = ∫_x^ℓ p <= P0(ℓ-x). For x < x0, θ(x) <= M <= P0(ℓ-x0) < P0(ℓ-x). ∎

## 4. Case B: resident with δ >= 30 (PROVED, any ℓ >= 6.55)

Take D = 1.05 (so D ≠ δ), w = 6.55, φ = sin(π(ℓ-x)/w) on [ℓ-w,ℓ] and 0 elsewhere. Then φ(0) = 0, ∫φ'²/∫φ² = π²/w², and by Lemma 5 and the symmetry of sin² about the middle of the interval, ∫θφ² <= P(δ)(w/2)∫φ². So

    Λ(D) >= 1 - 1/(4D) - P(δ)w/2 - Dπ²/w².

P(δ) = 1/δ + √(1/δ² + 1/(3δ)) is decreasing, so the worst case is δ = 30, P(30) = (1+√11)/30 = 0.14389. Rounding each subtracted term up gives a lower bound of 1 - 0.23810 - 0.47124 - 0.24155 > 0.049. This is uniform in δ >= 30 and in ℓ, so it covers every persistent δ >= 30 right up to the upper endpoint. ∎

## 5. Case A: resident with δ <= 30

**A1: δ <= 1/2 (PROVED, any ℓ).** By (3), G = (1/2δ - 1)∫φ² + ∫θφ² + φ(0)²/2 > 0. This covers every D near d_low whenever d_low < α²/2r, however close D is to d_low. ∎

**A2: 1/2 <= δ <= 30.** This replaces the half-line and compactness argument of the sketch by an explicit bound.

**Lemma 6 (PROVED).** With a = θ(0),

    G >= a³/(2δ) - ℓe^{-ℓ/δ}(2P0 + 1/3).                                                      (5)

*Proof.* Put W = e^{-x/δ}g and q = e^{-x/δ}θ'. By (1), q' = -W/δ, so q(x) = -e^{-ℓ/δ}P0 + (1/δ)∫_x^ℓ W. Put K(t) = ∫_0^t J = ∫_0^t (t-s)g(s)ds. Then

    G = ∫_0^ℓ qJ = (1/δ)∫_0^ℓ W(t)K(t)dt - e^{-ℓ/δ}P0K(ℓ).                                    (6)

*Positive term.* g >= W, so K(t) >= ∫_0^t (t-s)W(s)ds, and ∫WK >= (1/2)∬|t-s|W(s)W(t)ds dt. Let m = ∫W. By q(0) = a/δ, m = a + δP0e^{-ℓ/δ} >= a. Since 0 <= W <= 1/4 has mass m, ∫|t-s|W(t)dt is least when W = 1/4 on |t-s| <= 2m, so it is at least (1/4)(2m)² = m². Hence the double integral is at least m³ and the positive term at least m³/2δ >= a³/2δ.
*Negative term.* J is increasing with J(ℓ) = δP0, so K(ℓ) <= ℓδP0, and δP0² <= 2P0 + 1/3 by (4). ∎

**Lemma 7 (lower bound at the source, PROVED).** For δ >= 1/2 let c = √((4δ-1)/2), and suppose ℓ > ℓ0 := 2δ(π - arctan c)/c. Then

    θ(0) >= A(δ) := (1/2)(1 - 1/4δ) · c/√(1+c²) · e^{-π/c},                                   (7)

and A is increasing in δ.
*Proof.* Let k = c/2δ, so δk² = (1/2)(1-1/4δ) =: λ, and ψ = e^{x/2δ}sin(k(ℓ0-x)) on [0,ℓ0]. As kℓ0 = π - arctan c lies in (0,π), ψ > 0 on [0,ℓ0). Also δψ'(0) = ψ(0), ψ(ℓ0) = 0, and δψ'' - ψ' + ψ = (1 - 1/4δ - δk²)ψ = λψ. Set z = εψ with ε = λ/max ψ, so 0 < z <= λ on [0,ℓ0). Claim: θ >= z on [0,ℓ0]. Otherwise, as θ > 0 on [0,ℓ0], the largest ρ with θ >= ρz satisfies 0 < ρ < 1, and h = θ - ρz >= 0 vanishes at some x1. x1 ≠ ℓ0 because θ(ℓ0) > 0. Where h = 0, δh'' - h' = -θ(1-θ) + ρz(1-λ) = ρz(ρz - λ) < 0. If x1 > 0, then h' = 0 and h'' >= 0 there, a contradiction. If x1 = 0, then δh'(0) = h(0) = 0, so h''(0) < 0 and h < 0 just right of 0, a contradiction.
So θ(0) >= λψ(0)/max ψ, with ψ(0) = sin(arctan c) = c/√(1+c²) and max ψ <= e^{ℓ0/2δ} <= e^{π/c}. Each factor of A increases with δ. ∎

For 1/2 <= δ <= 30, ℓ0 < 2πδ/c = 2√2πδ/√(4δ-1), which is increasing for δ >= 1/2, so ℓ0 < 24.5.

**Conclusion of A2 for ℓ >= 400 (PROVED).** By (5), (7) and (4), G > 0 follows from

    A(δ)³ > R(δ,ℓ) := ℓe^{-ℓ/δ}[4(1+√(1+δ/3)) + 2δ/3].                                       (8)

R is increasing in δ, and decreasing in ℓ for ℓ >= δ; so it is enough to take ℓ = 400. A is increasing in δ, so on each piece compare A³ at the left end with R at the right end (rounded safely; interval arithmetic in `check.txt`):

| δ in | A(left)³ is more than | R(right, 400) is less than |
|---|---|---|
| [1/2, 5] | 4.8e-9 | 1e-30 |
| [5, 20] | 4.2e-3 | 2.4e-5 |
| [20, 30] | 2.58e-2 | 2.42e-2 |

So G > 0 for every δ in [1/2,30] and every ℓ >= 400. ∎

## 6. Theorem

**Theorem (PROVED, given the CITED standard facts in sections 1 and 3).** Let r, α, L > 0 with rL/α >= 400. For every D for which the resident v_D exists, there is d ≠ D such that a rare species with rate d has a positive invasion rate into (0, v_D), and (0, v_D) is not globally stable. Explicitly:
- if D <= 30α²/r, every d slightly larger than D invades;
- if D >= 30α²/r, the slow mutant d = 1.05α²/r invades, at rate at least 0.049r.

So no D* satisfies (I). **Specified example:** r = 1, α = 1, L = 400 (first review computed d_low ≈ 0.25000385, d_high ≈ 64,683).

**Exact label:** negative answer to the nonvacuous existence-of-optimal-dispersal interpretation of Conjecture 3, for rL/α >= 400 (that is: for every r, α, L > 0 with rL/α >= 400, no persistent dispersal rate D* makes (0, v_{D*}) globally stable against every d ≠ D*); not a disproof of the literal Conjecture 3.

*Remark.* Both invaders can be chosen to persist alone (first review, numerically), so restricting d to persistent rates does not rescue the conjecture.

*Not vacuous:* L > L*, since (survey (2.6)) L*(d) at d = α²/r is 2(π - arctan √3)/√3 = 4π/(3√3) < 2.5 in units α/r. So (d_low, d_high) is non-empty.
*Every D:* the cases δ <= 1/2, 1/2 <= δ <= 30 and δ >= 30 have no upper or lower cut-off, so D near either endpoint is included. For mutants close to D the invasion rate may tend to 0 as D → d_low, but it is positive for each D (numerically, first review: the mutant d = 1.05α²/r invades at about 0.75r near d_low when ℓ = 400; COMPUTED, not used in the proof).

**Corollary for weak advection (PROVED).** With r and L fixed, (I) fails for every α <= rL/400. The survey suggests small α as the regime where existence of D(α) might be provable; in the intended form it fails there.

## 7. Kill tests

K1 not triggered: G > 0 for δ <= 30, ℓ >= 400 (section 5). K2: the half-line lemma is not needed; Lemma 7 supplies the lower bound. K3 not triggered: (4) and section 4. K4 not triggered: section 6.

## 8. What is not shown

- Nothing for rL/α < 400. The constant 400 is a proof artefact, not a threshold. Short rivers stay open, and an uninvadable rate may exist there: the first review's exploratory numerics (COMPUTED, one grid, 60 mutant rates) were finite searches that detected no invader at ℓ = 10 and 20, and found invaders at ℓ = 50 and 100.
- Nothing at the exact endpoints d_low, d_high, where no resident exists.
- Earlier expectations ran the other way, and this result does not contradict any proved theorem. Lou & Lutscher 2014 found an intermediate evolutionarily stable rate in their spatially implicit analysis of hostile boundaries; the wording that under zero Dirichlet conditions such a rate "seems to" evolve is from the later summary in Lam, Lou & Lutscher 2014. Xiang & Fang 2019 prove local stability of an intermediate rate in a two-patch model with a lethal downstream end. Hao, Lam & Lou prove a finite ESS for finite loss b slightly above 3/2 when 3/2 < ℓ < 51/2 (their Thm 1.11, 1.13c). Our exploratory short-river searches are consistent with an ESS for small ℓ.
- **Priority disclosure.** No novelty is claimed. Four relevant full texts have not been read: Jin & Zhou 2026 (J. Math. Biol., three-patch model); Lou & Lutscher 2014; Wang, Xu & Zhou 2024 (SIAM, finite flow-boundary parameters); Li, Cheng, Feng & Zhou 2025 (Stud. Appl. Math., 10.1111/sapm.70049, open patch model). A GitHub code search for "2004.07978" returned only a partial answer and was not repeated (repositories, issues and the phrase search found nothing). Two fresh literature searches by the final reviewer found no proof or counterexample for the same continuous problem.
- Nothing about the literal Conjecture 3 (trivially true, section 1), finite loss b, or variable r.
- No claim about what the invasion leads to (replacement or coexistence), and no claim of novelty.
- No numerical solution of (1) was run by the solver; `check.py` checks identities and the constants only.

Credits: Speirs & Gurney (model, persistence); Lam, Liu & Lou, and earlier Lam, Lou & Lutscher (conjecture); Lou & Zhou (gradient formula); Hao, Lam & Lou (finite-b ESS theory); Lou & Lutscher (hostile-boundary analysis); Xiang & Fang (two-patch result); Jin & Zhou 2026 and Li, Cheng, Feng & Zhou 2025 (patch models; see the priority disclosure above). The two-regime idea is the gate reader's sketch.
