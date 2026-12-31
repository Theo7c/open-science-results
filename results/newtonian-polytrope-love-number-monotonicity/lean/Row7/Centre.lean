import Row7.Basic

/-!
# Expansions at the centre, proved from the equation (no analyticity is assumed)
-/

namespace Row7

open Set Filter Topology Asymptotics

/-- Second-order Taylor bound for `(1 - t)^n` at `t = 0+`. -/
lemma rpow_taylor (n : ℝ) :
    (fun t : ℝ => (1 - t) ^ n - (1 - n * t + n * (n - 1) / 2 * t ^ 2))
      =o[𝓝[>] 0] fun t => t ^ 2 := by
  have hb : (0 : ℝ) < 1 := one_pos
  have d1 : ∀ (p : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 - t) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
    intro p t ht
    have h1 : 1 - t ≠ 0 := by have := ht.2; intro h; linarith
    have := ((hasDerivAt_id t).const_sub 1).rpow_const (p := p) (Or.inl h1)
    exact this.congr_deriv (by simp only [id]; ring)
  have lim : ∀ p : ℝ, Tendsto (fun t : ℝ => (1 - t) ^ p) (𝓝[>] 0) (𝓝 1) := by
    intro p
    have h : ContinuousAt (fun t : ℝ => (1 - t) ^ p) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp))
    have h' := h.tendsto
    simp only [sub_zero, Real.one_rpow] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_pow_right (k := 1) one_ne_zero
  -- second derivative
  set g1 : ℝ → ℝ := fun t => -(n * (1 - t) ^ (n - 1)) - (-n + n * (n - 1) * t) with hg1
  have g1d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g1 (n * (n - 1) * (1 - t) ^ (n - 1 - 1) - n * (n - 1)) t := by
    intro t ht
    have := (((d1 (n - 1) t ht).const_mul n).fun_neg).fun_sub
      (((hasDerivAt_id t).const_mul (n * (n - 1))).const_add (-n))
    exact this.congr_deriv (by ring)
  have g1lim : Tendsto g1 (𝓝[>] 0) (𝓝 0) := by
    have := (((lim (n - 1)).const_mul n).neg).sub ((idlim.const_mul (n * (n - 1))).const_add (-n))
    refine (show Tendsto g1 (𝓝[>] 0) (𝓝 (-(n * 1) - (-n + n * (n - 1) * 0))) from this).trans ?_
    rw [show -(n * 1) - (-n + n * (n - 1) * 0) = 0 by ring]
  have g2o : (fun t : ℝ => n * (n - 1) * (1 - t) ^ (n - 1 - 1) - n * (n - 1))
      =o[𝓝[>] 0] fun t => t ^ 0 := by
    simp only [pow_zero]
    rw [isLittleO_one_iff]
    have := ((lim (n - 1 - 1)).const_mul (n * (n - 1))).sub_const (n * (n - 1))
    rwa [mul_one, sub_self] at this
  have g1o := isLittleO_of_deriv hb g1d g1lim g2o
  have g0d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 - t) ^ n - (1 - n * t + n * (n - 1) / 2 * t ^ 2)) (g1 t) t := by
    intro t ht
    have := (d1 n t ht).fun_sub ((((hasDerivAt_id t).const_mul n).const_sub 1).fun_add
      ((hasDerivAt_pow 2 t).const_mul (n * (n - 1) / 2)))
    exact this.congr_deriv (by simp only [hg1]; push_cast; ring)
  have g0lim : Tendsto (fun t : ℝ => (1 - t) ^ n - (1 - n * t + n * (n - 1) / 2 * t ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have := (lim n).sub (((idlim.const_mul n).const_sub 1).add
      ((tendsto_pow_right two_ne_zero).const_mul (n * (n - 1) / 2)))
    refine this.trans ?_
    rw [show (1 : ℝ) - (1 - n * 0 + n * (n - 1) / 2 * 0) = 0 by ring]
  exact isLittleO_of_deriv hb g0d g0lim g1o

namespace LaneEmden

variable {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
include H

/-- One integration step: an expansion of `ξ² θ^n` gives one of `θ'` and `θ`. -/
lemma step {p p' P P' : ℝ → ℝ} {k : ℕ}
    (hP : ∀ x, HasDerivAt P (x ^ 2 * p x) x) (hP0 : P 0 = 0)
    (ho : (fun x => θ x ^ n - p x) =o[𝓝[>] 0] fun x => x ^ k)
    (hp' : ∀ x, p' x * x ^ 2 = P x)
    (hQ : ∀ x, HasDerivAt P' (p' x) x) (hQ0 : P' 0 = 1) :
    (fun x => θ' x + p' x) =o[𝓝[>] 0] (fun x => x ^ (k + 1)) ∧
    (fun x => θ x - (1 - (P' x - 1))) =o[𝓝[>] 0] (fun x => x ^ (k + 2)) := by
  have Pt : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have := (hP 0).continuousAt.tendsto
    rw [hP0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have Qt : Tendsto P' (𝓝[>] 0) (𝓝 1) := by
    have := (hQ 0).continuousAt.tendsto
    rw [hQ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have flux : (fun x => x ^ 2 * θ' x + P x) =o[𝓝[>] 0] fun x => x ^ (k + 2 + 1) := by
    refine isLittleO_of_deriv H.pos_radius (g' := fun x => -(x ^ 2 * θ x ^ n) + x ^ 2 * p x)
      (fun x hx => (H.flux_deriv hx).fun_add (hP x)) (by simpa using H.flux_tendsto.add Pt) ?_
    have := (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).mul_isLittleO ho
    refine (this.neg_left).congr (fun x => ?_) (fun x => ?_)
    · ring
    · rw [← pow_add, add_comm]
  have d1 : (fun x => θ' x + p' x) =o[𝓝[>] 0] fun x => x ^ (k + 1) := by
    have := (isBigO_refl (fun x : ℝ => (x ^ 2)⁻¹) (𝓝[>] 0)).mul_isLittleO flux
    refine this.congr' ?_ ?_
    · filter_upwards [eventually_pos_right] with x hx
      have : x ≠ 0 := hx.ne'
      rw [← hp' x]
      field_simp
    · filter_upwards [eventually_pos_right] with x hx
      have : x ≠ 0 := hx.ne'
      rw [show x ^ (k + 2 + 1) = x ^ 2 * x ^ (k + 1) by rw [← pow_add]; congr 1; omega]
      field_simp
  refine ⟨d1, ?_⟩
  refine isLittleO_of_deriv H.pos_radius (g' := fun x => θ' x + p' x) (k := k + 1)
    (fun x hx => ?_) ?_ d1
  · exact ((H.deriv x hx).fun_sub (((hQ x).sub_const 1).const_sub 1)).congr_deriv (by ring)
  · have := H.tendsto_θ.sub ((Qt.sub_const 1).const_sub 1)
    simpa using this

lemma exp0 : (fun x => θ x ^ n - 1) =o[𝓝[>] 0] fun x => x ^ 0 := by
  simp only [pow_zero]
  rw [isLittleO_one_iff]
  have := H.tendsto_θ.rpow_const (p := n) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at this
  simpa using this.sub_const 1

lemma expθ2 : (fun x => θ x - (1 - x ^ 2 / 6)) =o[𝓝[>] 0] fun x => x ^ 2 := by
  have h := (H.step (p := fun _ => 1) (P := fun x => x ^ 3 / 3) (p' := fun x => x / 3)
    (P' := fun x => 1 + x ^ 2 / 6) (k := 0)
    (fun x => ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by push_cast; ring))
    (by norm_num) H.exp0 (fun x => by ring)
    (fun x => (((hasDerivAt_pow 2 x).div_const 6).const_add 1).congr_deriv (by push_cast; ring))
    (by norm_num)).2
  exact h.congr_left (fun x => by ring)

/-- `1 - θ → 0+`. -/
lemma tendsto_one_sub : Tendsto (fun x => 1 - θ x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using H.tendsto_θ.const_sub 1, ?_⟩
  filter_upwards [H.near] with x hx
  exact sub_pos.2 (H.θ_lt_one hx)

/-- `θ^n` expanded to second order in `1 - θ`. -/
lemma taylorθ : (fun x => θ x ^ n - (1 - n * (1 - θ x) + n * (n - 1) / 2 * (1 - θ x) ^ 2))
    =o[𝓝[>] 0] fun x => (1 - θ x) ^ 2 := by
  have := (rpow_taylor n).comp_tendsto H.tendsto_one_sub
  refine this.congr (fun x => ?_) (fun x => rfl)
  simp

lemma one_sub_isBigO : (fun x => 1 - θ x) =O[𝓝[>] 0] fun x => x ^ 2 := by
  have a : (fun x : ℝ => x ^ 2 / 6) =O[𝓝[>] 0] fun x => x ^ 2 :=
    ((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).const_mul_left (1 / 6)).congr_left
      (fun x => by ring)
  exact (a.sub H.expθ2.isBigO).congr_left (fun x => by ring)

lemma expT2 : (fun x => θ x ^ n - (1 - n * x ^ 2 / 6)) =o[𝓝[>] 0] fun x => x ^ 2 := by
  have o4 : (fun x => (1 - θ x) ^ 2) =o[𝓝[>] 0] fun x => x ^ 2 :=
    (H.one_sub_isBigO.pow 2).trans_isLittleO
      ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).congr_left (fun x => by ring))
  have a := H.taylorθ.trans o4
  have b := H.expθ2.const_mul_left n
  have c := o4.const_mul_left (n * (n - 1) / 2)
  exact ((a.add b).add c).congr_left (fun x => by ring)

lemma expθ4 : (fun x => θ x - (1 - x ^ 2 / 6 + n * x ^ 4 / 120)) =o[𝓝[>] 0] fun x => x ^ 4 := by
  have h := (H.step (p := fun x => 1 - n * x ^ 2 / 6) (P := fun x => x ^ 3 / 3 - n * x ^ 5 / 30)
    (p' := fun x => x / 3 - n * x ^ 3 / 30)
    (P' := fun x => 1 + x ^ 2 / 6 - n * x ^ 4 / 120) (k := 2)
    (fun x => (((hasDerivAt_pow 3 x).div_const 3).fun_sub
      (((hasDerivAt_pow 5 x).const_mul n).div_const 30)).congr_deriv (by push_cast; ring))
    (by norm_num) H.expT2 (fun x => by ring)
    (fun x => ((((hasDerivAt_pow 2 x).div_const 6).const_add 1).fun_sub
      (((hasDerivAt_pow 4 x).const_mul n).div_const 120)).congr_deriv (by push_cast; ring))
    (by norm_num)).2
  exact h.congr_left (fun x => by ring)

lemma expT4 : (fun x => θ x ^ n - (1 - n * x ^ 2 / 6 + n * (8 * n - 5) / 360 * x ^ 4))
    =o[𝓝[>] 0] fun x => x ^ 4 := by
  have o4 : (fun x => (1 - θ x) ^ 2) =O[𝓝[>] 0] fun x => x ^ 4 :=
    (H.one_sub_isBigO.pow 2).congr_right (fun x => by ring)
  have a := H.taylorθ.trans_isBigO o4
  have b := H.expθ4.const_mul_left n
  -- `(1 - θ)² - x⁴/36 = o(x⁴)`
  have u : (fun x => (1 - θ x) - x ^ 2 / 6) =o[𝓝[>] 0] fun x => x ^ 2 :=
    H.expθ2.neg_left.congr_left (fun x => by ring)
  have v : (fun x => (1 - θ x) + x ^ 2 / 6) =O[𝓝[>] 0] fun x => x ^ 2 :=
    H.one_sub_isBigO.add
      (((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).const_mul_left (1 / 6)).congr_left
        (fun x => by ring))
  have w : (fun x => (1 - θ x) ^ 2 - x ^ 4 / 36) =o[𝓝[>] 0] fun x => x ^ 4 :=
    (u.mul_isBigO v).congr (fun x => by ring) (fun x => by ring)
  have c := w.const_mul_left (n * (n - 1) / 2)
  exact ((a.add b).add c).congr_left (fun x => by ring)

/-- `-θ'/ξ` to fourth order. -/
lemma expP4 : (fun x => -θ' x / x - (1 / 3 - n * x ^ 2 / 30 + n * (8 * n - 5) / 2520 * x ^ 4))
    =o[𝓝[>] 0] fun x => x ^ 4 := by
  set c := n * (8 * n - 5) / 360 with hc
  have h := (H.step (p := fun x => 1 - n * x ^ 2 / 6 + c * x ^ 4)
    (P := fun x => x ^ 3 / 3 - n * x ^ 5 / 30 + c * x ^ 7 / 7)
    (p' := fun x => x / 3 - n * x ^ 3 / 30 + c * x ^ 5 / 7)
    (P' := fun x => 1 + x ^ 2 / 6 - n * x ^ 4 / 120 + c * x ^ 6 / 42) (k := 4)
    (fun x => ((((hasDerivAt_pow 3 x).div_const 3).fun_sub
      (((hasDerivAt_pow 5 x).const_mul n).div_const 30)).fun_add
      (((hasDerivAt_pow 7 x).const_mul c).div_const 7)).congr_deriv (by push_cast; ring))
    (by norm_num) H.expT4 (fun x => by ring)
    (fun x => (((((hasDerivAt_pow 2 x).div_const 6).const_add 1).fun_sub
      (((hasDerivAt_pow 4 x).const_mul n).div_const 120)).fun_add
      (((hasDerivAt_pow 6 x).const_mul c).div_const 42)).congr_deriv (by push_cast; ring))
    (by norm_num)).1
  have := (isBigO_refl (fun x : ℝ => x⁻¹) (𝓝[>] 0)).mul_isLittleO h
  refine (this.neg_left).congr' ?_ ?_
  · filter_upwards [eventually_pos_right] with x hx
    have : x ≠ 0 := hx.ne'
    rw [hc]
    field_simp
    ring
  · filter_upwards [eventually_pos_right] with x hx
    have : x ≠ 0 := hx.ne'
    field_simp

end LaneEmden

end Row7
