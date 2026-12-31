import Mathlib

/-!
# Lane–Emden solutions with a finite first zero, and their first consequences
-/

namespace Row7

open Set Filter Topology Asymptotics

/-- `θ` (with derivative `θ'`) solves the Lane–Emden equation of index `n` on `(0, ξ₁)`,
`θ'' + 2θ'/ξ = -θ^n`, with `θ(0) = 1`, `θ'(0) = 0`, is positive on `[0, ξ₁)` and vanishes
at `ξ₁`. Here `θ ^ n` is the real power. -/
structure LaneEmden (n ξ₁ : ℝ) (θ θ' : ℝ → ℝ) : Prop where
  pos_radius : 0 < ξ₁
  cont : ContinuousOn θ (Icc 0 ξ₁)
  deriv : ∀ ξ ∈ Ioo 0 ξ₁, HasDerivAt θ (θ' ξ) ξ
  ode : ∀ ξ ∈ Ioo 0 ξ₁, HasDerivAt θ' (-(θ ξ ^ n) - 2 * θ' ξ / ξ) ξ
  init : θ 0 = 1
  init' : Tendsto θ' (𝓝[>] 0) (𝓝 0)
  pos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ
  zero : θ ξ₁ = 0

/-- If `g → 0` at `0+` and `g' = o(x^k)`, then `g = o(x^(k+1))`. -/
lemma isLittleO_of_deriv {g g' : ℝ → ℝ} {b : ℝ} {k : ℕ} (hb : 0 < b)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (g' x) x) (h0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (ho : g' =o[𝓝[>] 0] fun x => x ^ k) : g =o[𝓝[>] 0] fun x => x ^ (k + 1) := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 := isLittleO_iff.1 ho hε
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  have hu0 : (0 : ℝ) < u := hu
  filter_upwards [Ioo_mem_nhdsGT (lt_min hu0 hb)] with x hx
  have hx0 : 0 < x := hx.1
  have key : ∀ a ∈ Ioo 0 x, |g x - g a| ≤ ε * x ^ k * x := by
    intro a ha
    have hmem : ∀ t ∈ Icc a x, t ∈ Ioo 0 (min u b) := fun t ht =>
      ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc a x) (f := g) (f' := g')
      (C := ε * x ^ k)
      (fun t ht => (hg t ⟨(hmem t ht).1, lt_of_lt_of_le (hmem t ht).2 (min_le_right _ _)⟩).hasDerivWithinAt)
      (fun t ht => by
        have ht0 := (hmem t ht).1
        have := hsub ⟨ht0, lt_of_lt_of_le (hmem t ht).2 (min_le_left _ _)⟩
        simp only [mem_setOf_eq, norm_pow, Real.norm_of_nonneg ht0.le] at this
        exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 k) hε.le))
      (convex_Icc a x) (left_mem_Icc.2 ha.2.le) (right_mem_Icc.2 ha.2.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 ha.2.le)] at this
    refine this.trans (mul_le_mul_of_nonneg_left (by linarith [ha.1]) ?_)
    positivity
  have lim : Tendsto (fun a => |g x - g a|) (𝓝[>] 0) (𝓝 |g x - 0|) :=
    (tendsto_const_nhds.sub h0).abs
  have := le_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsGT hx0] with a ha using key a ha)
  rw [sub_zero] at this
  rw [Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hx0.le, pow_succ, ← mul_assoc]
  exact this

lemma isLittleO_pow_right {k m : ℕ} (h : k < m) :
    (fun x : ℝ => x ^ m) =o[𝓝[>] 0] fun x => x ^ k :=
  (isLittleO_pow_pow h).mono nhdsWithin_le_nhds

lemma tendsto_pow_right {k : ℕ} (hk : k ≠ 0) : Tendsto (fun x : ℝ => x ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ k) (𝓝 0) (𝓝 (0 ^ k)) := (continuous_pow k).tendsto 0
  rw [zero_pow hk] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma eventually_pos_right : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x :=
  eventually_mem_nhdsWithin

namespace LaneEmden

variable {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
include H

lemma pos' {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : 0 < θ ξ := H.pos ξ ⟨h.1.le, h.2⟩

lemma near : ∀ᶠ ξ in 𝓝[>] 0, ξ ∈ Ioo 0 ξ₁ := Ioo_mem_nhdsGT H.pos_radius

lemma tendsto_θ : Tendsto θ (𝓝[>] 0) (𝓝 1) := by
  have h := H.cont 0 (left_mem_Icc.2 H.pos_radius.le)
  unfold ContinuousWithinAt at h
  rw [H.init] at h
  refine h.mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsGT H.pos_radius]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

/-- The "flux" `ξ² θ'`. -/
lemma flux_deriv {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) :
    HasDerivAt (fun x => x ^ 2 * θ' x) (-(ξ ^ 2 * θ ξ ^ n)) ξ := by
  have h0 : ξ ≠ 0 := h.1.ne'
  refine ((hasDerivAt_pow 2 ξ).fun_mul (H.ode ξ h)).congr_deriv ?_
  push_cast
  field_simp
  ring

lemma flux_tendsto : Tendsto (fun x => x ^ 2 * θ' x) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_pow_right two_ne_zero).mul H.init'

lemma flux_strictAnti : StrictAntiOn (fun x => x ^ 2 * θ' x) (Ioo 0 ξ₁) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (H.flux_deriv hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioo] at hx
  rw [(H.flux_deriv hx).deriv]
  have := Real.rpow_pos_of_pos (H.pos' hx) n
  have : 0 < x ^ 2 := pow_pos hx.1 2
  exact neg_neg_of_pos (by positivity)

lemma θ'_neg {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : θ' ξ < 0 := by
  have hm : ξ / 2 ∈ Ioo 0 ξ₁ := ⟨by linarith [h.1], by linarith [h.1, h.2]⟩
  have h1 : (ξ / 2) ^ 2 * θ' (ξ / 2) ≤ 0 := by
    refine ge_of_tendsto H.flux_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT hm.1] with y hy
    exact (H.flux_strictAnti ⟨hy.1, hy.2.trans hm.2⟩ hm hy.2).le
  have h2 : ξ ^ 2 * θ' ξ < (ξ / 2) ^ 2 * θ' (ξ / 2) :=
    H.flux_strictAnti hm h (by linarith [h.1])
  have h3 : ξ ^ 2 * θ' ξ < 0 := lt_of_lt_of_le h2 h1
  by_contra hc
  have : 0 ≤ ξ ^ 2 * θ' ξ := mul_nonneg (sq_nonneg _) (not_lt.1 hc)
  linarith

lemma θ_strictAnti : StrictAntiOn θ (Ico 0 ξ₁) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (H.cont.mono Ico_subset_Icc_self) (fun x hx => ?_)
  rw [interior_Ico] at hx
  rw [(H.deriv x hx).deriv]
  exact H.θ'_neg hx

lemma θ_lt_one {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : θ ξ < 1 := by
  have := H.θ_strictAnti (left_mem_Ico.2 H.pos_radius) ⟨h.1.le, h.2⟩ h.1
  rwa [H.init] at this

/-- `θ'` has a strictly negative limit at the surface. -/
lemma surface_slope (hn : 0 ≤ n) : ∃ L < 0, Tendsto θ' (𝓝[<] ξ₁) (𝓝 L) := by
  have h1 := H.pos_radius
  set h : ℝ → ℝ := fun x => x ^ 2 * θ' x with hh
  set g : ℝ → ℝ := fun x => h x + ξ₁ ^ 2 * x with hg
  have gd : ∀ x ∈ Ioo 0 ξ₁, HasDerivAt g (-(x ^ 2 * θ x ^ n) + ξ₁ ^ 2) x := by
    intro x hx
    have := (H.flux_deriv hx).add ((hasDerivAt_id x).const_mul (ξ₁ ^ 2))
    rw [mul_one] at this
    exact this
  have gmono : MonotoneOn g (Ioo 0 ξ₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (gd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioo] at hx
      exact (gd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hx
      rw [(gd x hx).deriv]
      have a : θ x ^ n ≤ 1 := Real.rpow_le_one (H.pos' hx).le (H.θ_lt_one hx).le hn
      have b : x ^ 2 ≤ ξ₁ ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
      have c : x ^ 2 * θ x ^ n ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) a
      linarith
  have gbdd : BddAbove (g '' Ioo 0 ξ₁) := by
    refine ⟨ξ₁ ^ 2 * ξ₁, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have a : h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (H.θ'_neg hx).le
    have b : ξ₁ ^ 2 * x ≤ ξ₁ ^ 2 * ξ₁ := mul_le_mul_of_nonneg_left hx.2.le (sq_nonneg _)
    simp only [hg]
    linarith
  have glim := gmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 h1) gbdd
  set M := sSup (g '' Ioo 0 ξ₁)
  have hlim : Tendsto h (𝓝[<] ξ₁) (𝓝 (M - ξ₁ ^ 2 * ξ₁)) := by
    have : Tendsto (fun x => ξ₁ ^ 2 * x) (𝓝[<] ξ₁) (𝓝 (ξ₁ ^ 2 * ξ₁)) :=
      ((continuous_const.mul continuous_id).tendsto ξ₁).mono_left nhdsWithin_le_nhds
    refine (glim.sub this).congr (fun x => ?_)
    simp [hg]
  have hneg : M - ξ₁ ^ 2 * ξ₁ < 0 := by
    have hm : ξ₁ / 2 ∈ Ioo 0 ξ₁ := ⟨by linarith, by linarith⟩
    have a : h (ξ₁ / 2) < 0 := mul_neg_of_pos_of_neg (pow_pos hm.1 2) (H.θ'_neg hm)
    refine lt_of_le_of_lt (le_of_tendsto hlim ?_) a
    filter_upwards [Ioo_mem_nhdsLT hm.2] with y hy
    exact (H.flux_strictAnti hm ⟨hm.1.trans hy.1, hy.2⟩ hy.1).le
  refine ⟨(M - ξ₁ ^ 2 * ξ₁) / ξ₁ ^ 2, div_neg_of_neg_of_pos hneg (pow_pos h1 2), ?_⟩
  have sq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[<] ξ₁) (𝓝 (ξ₁ ^ 2)) :=
    ((continuous_pow 2).tendsto ξ₁).mono_left nhdsWithin_le_nhds
  refine (hlim.div sq (pow_ne_zero 2 h1.ne')).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h1] with x hx
  have : x ≠ 0 := hx.1.ne'
  simp only [Pi.div_apply, hh]
  field_simp

lemma tendsto_surface : Tendsto θ (𝓝[<] ξ₁) (𝓝 0) := by
  have h := H.cont ξ₁ (right_mem_Icc.2 H.pos_radius.le)
  unfold ContinuousWithinAt at h
  rw [H.zero] at h
  refine h.mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsLT H.pos_radius]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

end LaneEmden

end Row7
