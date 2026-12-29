# Two stationary laws and global convergence for the mean-field process (2.6)

Source: Maximiliano Altamirano, Roberto Cortez, Matthieu Jonckheere and Lasse Leskelä, arXiv:2108.06386v1, cited below as [ACJL]. Question: their Remark 3.5.

Status: AI-written and AI-reviewed, not peer reviewed; no human has checked it. Same-family first review (Claude Opus 5.6, medium effort): HOLDS WITH FIXES, no mathematical error. Different-family final review (GPT-6.2 Sol, medium effort): result HOLDS WITH CHANGES, explanation HOLDS, novelty HOLDS WITH CHANGES. Two different-family re-checks of the revised text (GPT-6.2 Sol, low effort): round 1 asked for one attribution fix, round 2 HOLDS on all three. Claims are labelled PROVED (full argument here) or CITED. The main theorem is PROVED conditional on one cited fact: existence and uniqueness of the linear process with a given input ([ACJL, Lemma 4.1]). There are no non-rigorous steps and no known gap. No novelty or priority claim; see section 7.

## 0. Setting

Parameters μ, γ, κ, ρ > 0 (κ need not be an integer). The process (2.6) of [ACJL] is

dZ_t = −μ Z_t dt − Z_{t−} ∫ 1{u ≤ γ Z_{t−}} N(dt,du) + ρ ∫ 1{u ≤ γ E[Z_t]} M(dt,du),

with N, M independent Poisson random measures on ℝ₊² of intensities dt du and κ dt du, independent of Z₀ ≥ 0.
Measuring potential in units of ρ and time in units of 1/μ replaces γ by ργ/μ and leaves κ alone, so **from here ρ = μ = 1**. Write

- r_t = E[Z_t], a_t = κγ r_t (the rate of upward jumps), m₂(t) = E[Z_t²];
- p = 1 − e^{−γ}, θ = κp;
- g(x) = 1 − exp(−γ(1 − e^{−x})) for x ≥ 0. Then g(0) = 0, g(∞) = p, and g′(x) = γe^{−x}exp(−γ(1 − e^{−x})) satisfies 0 < g′(x) ≤ γe^{−x}.

**Solution.** E[Z₀] < ∞ is part of the hypothesis, because (2.6) uses E[Z_t] as a rate. [ACJL, Theorem 3.2] (CITED) gives a unique strong solution, with t ↦ r_t continuous, for a deterministic start. For random Z₀ with E[Z₀] < ∞ the fixed-point argument is written out below (*Well-posedness*); it uses no second moment. Nothing here needs κ to be an integer. A *stationary law* is a law ν on [0,∞) with finite mean such that Z₀ ~ ν implies Z_t ~ ν for all t. W₁ is the 1-Wasserstein distance.

**Linear process.** For a continuous bounded input α : [0,∞) → [0,∞), let Y be the process with the same decay and resets whose upward jumps (size 1) have rate α_t. By [ACJL, Lemma 4.1] (CITED), stated for a deterministic start and applied conditionally on the initial state Y₀, which is independent of N and M, it exists and is unique. So Z is the linear process with input a.

**Well-posedness (PROVED, given [ACJL, Lemma 4.1]; written out at the final reviewer's request; it uses Lemma 4 of section 3, whose proof does not use this paragraph).** Fix T > 0 with κγ(1 − e^{−T}) < 1, and a start Y₀ = Z₀ with E[Z₀] < ∞. For continuous α on [0,T], Y^α_t ≤ Z₀ + J_t, where J counts the upward jumps, so E[sup_{t≤T} Y^α_t] < ∞. Y^α has no jump at any fixed time almost surely, so t ↦ E[Y^α_t] is continuous by dominated convergence. Put Γ(α)_t = κγE[Y^α_t]. Lemma 4 with the same start gives sup_{[0,T]}|Γ(α) − Γ(α′)| ≤ κγ(1 − e^{−T}) sup_{[0,T]}|α − α′|. So Γ is a contraction of the nonnegative continuous functions on [0,T], a complete metric space under the sup norm, into itself, and it has exactly one fixed point a. Then Z = Y^a solves (2.6) on [0,T], and every solution with continuous mean has this form. Restart at T from the law of Z_T, which has finite mean, and concatenate the intervals. This gives exactly one global solution with continuous mean, from any start with finite mean.

## Theorem (PROVED, conditional on the cited existence and uniqueness of the linear process, [ACJL, Lemma 4.1])

Let θ > 1.

- **(i)** δ₀ is stationary. If E[Z₀] > 0, then inf_t E[Z_t] > 0. In particular the law of Z_t is never δ₀ and does not converge weakly to δ₀. So δ₀ is reached, at a finite time or in the limit, only from Z₀ = 0 a.s.
- **(ii)** There is exactly one stationary law other than δ₀. It is ν_{a*}, the stationary law of the linear process with constant input a*, where a* > 0 is the unique root of Φ(a) = κ, and
  Φ(a) = ∫₀^∞ exp(−∫₀^u g(w/a) dw) du.
- **(iii)** If 0 < E[Z₀] < ∞, then E[Z_t] → a*/(κγ) and W₁(law(Z_t), ν_{a*}) → 0 as t → ∞. In particular Z_t converges in law to ν_{a*}. No second-moment assumption on Z₀ is needed.

For θ ≤ 1, δ₀ is the only stationary law.

Not shown: any rate of convergence; anything for solutions with E[Z_t] = ∞ (see Remark 1); anything about the finite network.

## 1. Bounds

**Lemma 1.** Let 0 < E[Z₀] < ∞.
(a) E∫₀^t Z_s² ds < ∞ for every t, and r_t = r₀ + ∫₀^t [(κγ − 1) r_s − γ m₂(s)] ds.
(b) r_t ≤ max(r₀, κ − 1/γ) for all t.
(c) For every s₀ > 0, sup_{t ≥ s₀} m₂(t) < ∞, so r is Lipschitz on [s₀,∞).
(d) If θ > 1, then inf_t r_t > 0.

*Proof.* (a) Let J_t be the number of upward jumps up to t, so E J_t = ∫₀^t a_s ds < ∞. Resets remove Σ Z_{s−} in total, and Σ_{resets s ≤ t} Z_{s−} = Z₀ + J_t − ∫₀^t Z_s ds − Z_t ≤ Z₀ + J_t. Resets have intensity γZ_{s−}, so by the compensation formula for nonnegative predictable integrands, γE∫₀^t Z_s² ds = E Σ Z_{s−} ≤ r₀ + E J_t < ∞. Taking expectations in the displayed identity gives the formula.

(b) m₂ ≥ r² by Jensen, so r is absolutely continuous with r′ ≤ (κγ − 1) r − γr² almost everywhere. This is ≤ 0 whenever r ≥ κ − 1/γ.

(c) By (a), m₂(s) < ∞ for almost every s, so pick s ∈ (0, s₀) with m₂(s) < ∞. Resets only lower the path, so for t ≥ s, Z_t ≤ Z_s e^{−(t−s)} + V_t with V_t = Σ_{jumps v ∈ (s,t]} e^{−(t−v)}. By (b), a ≤ A := sup a < ∞, so V_t is a Poisson sum with mean at most A and variance at most A/2. Hence m₂(t) ≤ 2m₂(s) + 2(A² + A/2). The Lipschitz property follows from (a).

(d) Let h_t = E[e^{−γZ_t}]. For φ(z) = e^{−γz}, the drift contributes γz e^{−γz}, the resets γz(1 − e^{−γz}), and the jumps a_t(e^{−γ} − 1)e^{−γz}. All are integrable, so h′ = γr_t − γθ r_t h_t (this is the computation in [ACJL, proof of Theorem 3.3]). Hence h_t is a convex combination of h₀ and 1/θ, so h_t ≤ max(h₀, 1/θ) < 1, using E[Z₀] > 0. Since γz ≥ 1 − e^{−γz}, γ r_t ≥ 1 − max(h₀, 1/θ) > 0. ∎

**Proof of (i).** If Z₀ = 0 a.s., then Z ≡ 0 solves (2.6), and is the solution by uniqueness. If E[Z₀] > 0, Lemma 1(d) gives inf r_t > 0, and h_t ≤ max(h₀, 1/θ) < 1 for all t. Since z ↦ e^{−γz} is bounded and continuous and equals 1 at 0, the law of Z_t neither equals δ₀ nor has it as a weak limit point. ∎

## 2. Renewal identity

**Lemma 2.** Let Y be the linear process with continuous bounded input α and E[Y₀] < ∞. Put
q(s,t) = exp(−∫_s^t α_v g(t − v) dv), and H₀(t) = P(no reset in (0,t]). Then

1 − H₀(t) = ∫₀^t γE[Y_s] q(s,t) ds, and H₀(t) ≤ q(0,t).

*Proof.* Start the process at 0 at time s and ignore resets: it is V_t = Σ_{jumps v ∈ (s,t]} e^{−(t−v)}. The resets are driven by N, which is independent of the jumps. So the probability of no reset in (s,t] is
E exp(−γ∫_s^t V_x dx) = E exp(−γ Σ_v (1 − e^{−(t−v)})) = exp(−∫_s^t α_v g(t − v) dv) = q(s,t),
by the exponential formula for Poisson processes.

If the process starts at Y₀ ≥ 0 at time 0, its reset-free path lies above V, so H₀(t) ≤ q(0,t).

On the event of at least one reset in (0,t], there is exactly one *last* reset, because E[number of resets] = γ∫₀^t E[Y_s] ds < ∞. Resets occur with intensity γY_{s−}, and after a reset at s the process restarts from 0, independently of the past. The compensation formula and the Markov property give
1 − H₀(t) = E Σ_{resets s ≤ t} 1{no reset in (s,t]} = ∫₀^t γE[Y_s] q(s,t) ds. ∎

For Z itself γE[Z_s] = a_s/κ, so

**(2.1)** ∫₀^t a_s q(s,t) ds = κ(1 − H₀(t)).

## 3. Exactly one nontrivial stationary law

**Lemma 3.** Φ is continuous and strictly increasing on (0,∞), with Φ(0+) = 1/p and Φ(∞) = ∞. So Φ(a) = κ has a root iff κ > 1/p, that is iff θ > 1, and the root is unique.

*Proof.* For fixed w > 0, a ↦ g(w/a) is continuous and strictly decreasing, so the integrand in Φ is strictly increasing in a for each u > 0. For a ≤ a₁ the integrand is at most exp(−∫₀^u g(w/a₁)dw), which is integrable in u since g(w/a₁) → p > 0 as w → ∞. Dominated convergence gives continuity and, since g(w/a) → p as a → 0, Φ(0+) = ∫e^{−pu}du = 1/p. As a → ∞, g(w/a) decreases to 0 and monotone convergence gives Φ → ∞. ∎

**Lemma 4 (coupling).** Let Y, Y′ be linear processes with inputs α, α′ and E[Y₀], E[Y′₀] < ∞, driven by the same N and M. Then D_t = E|Y_t − Y′_t| satisfies
D_t ≤ e^{−(t−s)} D_s + ∫_s^t e^{−(t−v)} |α_v − α′_v| dv for s ≤ t.

*Proof.* The decay contributes −|Y − Y′| dt. Jumps common to both leave Y − Y′ unchanged; jumps of only one of them occur at rate |α − α′| and change |Y − Y′| by at most 1. For resets, let y ≥ y′ be the two values. At rate γy′ both reset and the difference falls from y − y′ to 0. At rate γ(y − y′) only the larger resets, and the difference changes from y − y′ to y′, a change of 2y′ − y. The total rate of change is
−γy′(y − y′) + γ(y − y′)(2y′ − y) = −γ(y − y′)² ≤ 0.
All these terms are integrable over [s,t] by the argument of Lemma 1(a), which applies to any bounded input. So D is absolutely continuous with D′ ≤ −D + |α − α′| a.e., and Gronwall's inequality finishes. ∎

**Lemma 5.** For constant input a > 0 the linear process has exactly one stationary law ν_a with finite mean. It satisfies γ∫z ν_a(dz) = a/Φ(a), and it has a finite second moment.

*Proof.* Let P_t be the transition operator on laws with finite mean; it maps this set into itself since Y_t ≤ Y₀ + J_t. Lemma 4 with α = α′ = a gives W₁(P_tν, P_tν′) ≤ e^{−t}W₁(ν,ν′). The laws with finite mean are a complete metric space under W₁, so P₁ has exactly one fixed point ν_a. For any t, P₁P_tν_a = P_tP₁ν_a = P_tν_a, so P_tν_a is also fixed by P₁ and equals ν_a. So ν_a is stationary, and it is the only stationary law.

Start from ν_a and let m be its mean. Lemma 2 gives 1 − H₀(t) = γm∫₀^t exp(−a∫₀^{x} g(y)dy) dx, where x = t − s. As t → ∞, H₀(t) ≤ q(0,t) = exp(−a∫₀^t g) → 0. The integral tends to T(a) := ∫₀^∞ exp(−a∫₀^x g)dx, and the substitutions u = ax, w = ay give aT(a) = Φ(a). So γm = 1/T(a) = a/Φ(a).

Second moment: for every t, ν_a is the law of Y_t ≤ Y₀e^{−t} + V_t, where V_t is stochastically below a Poisson sum V_∞ with finite variance. Letting t → ∞, ν_a is stochastically dominated by the law of V_∞. ∎

**Proof of (ii).** Let ν be a stationary law of (2.6), with mean m. Along the stationary solution the input is the constant a = κγm, so ν is stationary for the linear process with that input. If a = 0 then m = 0 and ν = δ₀. If a > 0 then ν = ν_a by Lemma 5, and a = κγm = κa/Φ(a), so Φ(a) = κ. Conversely, if Φ(a) = κ, the linear process with input a started from ν_a has κγE[Y_t] = κa/Φ(a) = a for all t, so it solves (2.6) and ν_a is stationary for (2.6). By Lemma 3 such an a exists iff θ > 1, and it is then unique. ∎

## 4. The input converges: a_t → a*

Let θ > 1 and 0 < E[Z₀] < ∞. The solution restarted at a time s₀ > 0 is again a solution of (2.6), so by Lemma 1 we may shift time and assume:

**(4.1)** 0 < A₋ ≤ a_t ≤ A for all t ≥ 0, and a is Lipschitz on [0,∞).

**Internal time.** Let σ(t) = ∫₀^t a_v dv, a C¹ bijection of [0,∞) with inverse t(σ). Put b(σ) = 1/a_{t(σ)}, so t′(σ) = b(σ), 1/A ≤ b ≤ 1/A₋, and b is Lipschitz on [0,∞) (it is a composition of Lipschitz maps, with a bounded below). For 0 ≤ w ≤ σ let
L_σ(w) = t(σ) − t(σ − w) = ∫₀^w b(σ − y) dy, and S_σ(u) = exp(−∫₀^u g(L_σ(w)) dw).
Substituting w = σ(t) − σ(v) in (2.1), so that a_v dv = dw and t − v = L_σ(w), gives

**(4.2)** ∫₀^σ S_σ(u) du = κ(1 − H₀), with 0 ≤ H₀ ≤ S_σ(σ).

**Uniform domination.** L_σ(w) ≥ w/A and g is increasing, so S_σ(u) ≤ S̄(u) := exp(−∫₀^u g(w/A)dw). Since g(w/A) → p > 0, S̄ is integrable on [0,∞) and S̄(u) → 0. So H₀ → 0 as σ → ∞.

**Limit functions.** Let σ_n → ∞. The functions b(σ_n + ·) are uniformly bounded and uniformly Lipschitz, and on each compact set are defined for large n. By Arzelà–Ascoli and a diagonal argument, a subsequence converges locally uniformly on ℝ to a Lipschitz function β : ℝ → [1/A, 1/A₋]. Call any such β a *limit function*. For β put
L^β_σ(w) = ∫₀^w β(σ − y)dy, S^β_σ(u) = exp(−∫₀^u g(L^β_σ(w))dw), for σ ∈ ℝ and w, u ≥ 0.

**Lemma 6.** Every limit function β satisfies Ψ(σ) := ∫₀^∞ S^β_σ(u) du = κ for every σ ∈ ℝ.

*Proof.* Fix σ and apply (4.2) at σ_n + σ. For each w, L_{σ_n+σ}(w) → L^β_σ(w), uniformly for w in compact sets. As g is Lipschitz, S_{σ_n+σ}(u) → S^β_σ(u) for each u. The functions S_{σ_n+σ}(u)1{u ≤ σ_n + σ} are bounded by the integrable S̄(u), so dominated convergence gives ∫₀^{σ_n+σ} S_{σ_n+σ} du → Ψ(σ). The right side of (4.2) tends to κ. ∎

**Lemma 7 (averaging identity).** For every limit function β and every σ ∈ ℝ,

∫₀^∞ K_σ(w) [β(σ) − β(σ − w)] dw = 0, where K_σ(w) = g′(L^β_σ(w)) ∫_w^∞ S^β_σ(u)du > 0 and ∫₀^∞K_σ dw < ∞.

*Proof.* Let B be an antiderivative of β; it is C¹. Then L^β_σ(w) = B(σ) − B(σ − w), so ∂_σL^β_σ(w) = β(σ) − β(σ − w), continuous in (σ,w) and bounded in absolute value by 1/A₋. Also L^β_σ(w) ≥ w/A, so
|∂_σ g(L^β_σ(w))| ≤ γe^{−w/A}/A₋. **(4.3)**
Let I(σ,u) = ∫₀^u g(L^β_σ(w))dw. The integrand and its σ-derivative are continuous, so I is C¹ in σ, with ∂_σI(σ,u) = ∫₀^u g′(L^β_σ(w))[β(σ) − β(σ − w)]dw. By (4.3), |∂_σI| ≤ C := γA/A₋ for all σ and u.
Now S^β_σ(u) = e^{−I(σ,u)}, so |∂_σS^β_σ(u)| ≤ C S̄(u), which is integrable and does not depend on σ. So Ψ may be differentiated under the integral sign:
Ψ′(σ) = −∫₀^∞ S^β_σ(u) ∫₀^u g′(L^β_σ(w))[β(σ) − β(σ − w)] dw du.
The double integral converges absolutely (bounded by C∫S̄), so Fubini's theorem gives Ψ′(σ) = −∫₀^∞K_σ(w)[β(σ) − β(σ − w)]dw. By Lemma 6, Ψ is constant, so Ψ′ = 0. Positivity of K_σ holds because g′ > 0 and S^β_σ > 0. Finiteness: K_σ(w) ≤ γe^{−w/A}∫S̄. ∎

Dividing by the total mass, β(σ) is an average of its own past with a strictly positive density.

**Proposition 8.** a_t → a* as t → ∞.

*Proof.* Let b⁺ = limsup_{σ→∞} b(σ) and choose σ_n → ∞ with b(σ_n) → b⁺. Pass to a subsequence with limit function β. Then β(0) = b⁺, and for every y ∈ ℝ, β(y) = lim b(σ_n + y) ≤ b⁺. So in Lemma 7 at σ = 0 the integrand K₀(w)[b⁺ − β(−w)] is nonnegative and continuous and has integral 0. Since K₀ > 0, β(−w) = b⁺ for all w ≥ 0. Therefore L^β_0(w) = b⁺w, and Lemma 6 at σ = 0 reads
κ = ∫₀^∞ exp(−∫₀^u g(b⁺w)dw)du = Φ(1/b⁺).
By Lemma 3, 1/b⁺ = a*. The same argument for b⁻ = liminf b, with β ≥ b⁻ = β(0), gives 1/b⁻ = a*. So b⁺ = b⁻ = 1/a*, that is b(σ) → 1/a* and a_t → a*. ∎

## 5. The law converges

**Proof of (iii).** Proposition 8 gives E[Z_t] = a_t/(κγ) → a*/(κγ). Let Y be the linear process with constant input a*, started from Y₀ ~ ν_{a*} and driven by the same N and M as Z. Then Y_t ~ ν_{a*} for all t. Lemma 4 gives
W₁(law(Z_t), ν_{a*}) ≤ E|Z_t − Y_t| ≤ e^{−t}E|Z₀ − Y₀| + ∫₀^t e^{−(t−v)}|a_v − a*|dv.
The first term tends to 0. The second tends to 0 because a_v − a* is bounded and tends to 0. ∎

## 6. Remarks

1. **Infinite mean.** If E[Z₀] = ∞, the jump rate in (2.6) is infinite at time 0, so the equation as written has no solution started there, and the theorem says nothing. If some extended notion of solution has E[Z_s] < ∞ at one time s > 0, the theorem applies from s onwards. Existence and uniqueness for such an extension are not treated.
2. **Where each hypothesis is used.** θ > 1 enters only through the lower bound (Lemma 1(d)) and the existence of the root. Global convergence uses only g(0) = 0, g′ > 0 with integrable decay, and the two-sided bound on a.
3. **Consistency with [ACJL].** A reset-free age x under constant input a has weight exp(−a∫₀^x g)/T(a). The probability of no jump since the last reset is ∫₀^∞e^{−ax}dx/T(a) = 1/Φ(a) = 1/κ at a = a*, which is the limit in [ACJL, Corollary 3.6]. Similarly ∫e^{−γz}ν_{a*}(dz) = ∫₀^∞e^{−apx}dx/T(a) = 1/(pκ) = 1/θ, the limit in the proof of their Theorem 3.3.

## 7. Related work, credits and limits

No novelty or priority claim. The searches were bounded: web and arXiv searches by two AI reviewers and an AI reader, the arXiv source of [ACJL], and OpenAlex lists of citing works (titles, and abstracts where available).

- **[ACJL]:** the model (2.6), its well-posedness for deterministic starts (Theorem 3.2, Lemma 4.1), the threshold θ = 1, the limits in their Theorem 3.3 and Corollary 3.6, and the conjecture in Remark 3.5. Their section 5 asks for a rigorous proof.
- **Robert and Touboul (arXiv:1410.4072):** a linear-rate mean-field model of the same type. For zero baseline firing and ρ > 1, their Proposition 9 proves existence and uniqueness of the nontrivial stationary solution of that model.
- **Löcherbach and Monmarché (arXiv:2004.13353, Theorem 2.12):** global convergence from any start other than δ₀, for a saturating rate (ku) ∧ λ* under their condition (2.8). This is the closest global result known to us; it is a different model.
- **Fournier and Löcherbach (arXiv:1410.3263):** two invariant laws, with convergence proved only without their extra term and for a class of starts.
- **Cormier, Tanré and Veltz (arXiv:1810.08562):** global convergence for small interaction, using a renewal equation of the same style. **Cormier (arXiv:2002.08649):** local stability.
- **Drogoul and Veltz (J. Differential Equations 270 (2021) 809–842):** local attraction only, according to its abstract and Cormier's description. No full-paper review is documented; only the abstract and indexed text were relied on. The AI reader's attempt on the HAL copy was denied by a bot check and was not retried. The final AI reviewer reported that the paper's indexed text confirms the local scope, citing page 3 of an author-site copy. Its reply does not say whether it read more than that page.
- **Perthame, Rieutord and Salort (arXiv:2503.09157)** and **Dou, He, Perthame and Salort (arXiv:2612.25111):** global convergence for related age-structured or diffusive neuron models, by different equations and methods.
- **Background:** equation (2.1) is a mass-conservation equation of the age-structured ("time elapsed") neuron model of Pakdaman, Perthame and Salort. The averaging step resembles maximum-principle arguments for Volterra equations (Gripenberg, Londen and Staffans) and Feller's proof of the renewal theorem.

Not checked: the Springer journal version of [ACJL] (not reached), and one work that OpenAlex lists as citing [ACJL] but did not return.

Limits of the result: finite-mean laws and starts only (Remark 1); no rate of convergence; nothing about the finite network, other firing rates, or any real neurons or biological intervention.
