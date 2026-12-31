import Row7.Main

/-!
# Existence of the solution of Radau's equation that is regular at the centre

The source cites this as classical. It is proved here by a contraction argument, so it does not
have to be assumed.
-/

namespace Row7

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-- If `g → L ≥ 0` at the centre and `g` increases wherever it is negative, then `g ≥ 0`. -/
lemma nonneg_of_increasing_when_neg {g g' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) (h0 : Tendsto g (𝓝[>] 0) (𝓝 L))
    (hL : 0 ≤ L) (hsign : ∀ x ∈ Ioo (0 : ℝ) 1, g x < 0 → 0 ≤ g' x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x := by
  intro x₁ hx₁
  by_contra hcon
  have hneg : g x₁ < 0 := not_le.1 hcon
  have gc : ContinuousOn g (Ioo 0 1) := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, hgc₀⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 x₁ from
    Ioo_mem_nhdsGT hx₁.1).and (h0.eventually_const_lt (show g x₁ / 2 < L by linarith))).exists
  have sub : Icc c₀ x₁ ⊆ Ioo 0 1 := fun y hy =>
    ⟨lt_of_lt_of_le hc₀.1 hy.1, lt_of_le_of_lt hy.2 hx₁.2⟩
  have hK : IsCompact (Icc c₀ x₁ ∩ g ⁻¹' Ici (g x₁ / 2)) :=
    isCompact_Icc.of_isClosed_subset
      ((gc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨c, hc, hmax⟩ := hK.exists_isGreatest ⟨c₀, ⟨le_rfl, hc₀.2.le⟩, hgc₀.le⟩
  have hcge : g x₁ / 2 ≤ g c := hc.2
  have sub2 : Icc c x₁ ⊆ Ioo 0 1 := fun y hy => sub ⟨hc.1.1.trans hy.1, hy.2⟩
  have mono : MonotoneOn g (Icc c x₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (gc.mono sub2)
      (fun y hy => (hg y (sub2 (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_)
    have hyI := sub2 (interior_subset hy)
    rw [interior_Icc] at hy
    rw [(hg y hyI).deriv]
    refine hsign y hyI ?_
    by_contra h
    have : y ≤ c := hmax ⟨⟨hc.1.1.trans hy.1.le, hy.2.le⟩,
      show g x₁ / 2 ≤ g y by linarith [not_lt.1 h]⟩
    exact absurd this (not_le.2 hy.1)
  have := mono (left_mem_Icc.2 hc.1.2) (right_mem_Icc.2 hc.1.2) hc.1.2
  linarith

/-- Cut-off to `[0, 3]`. -/
noncomputable def cl (v : ℝ) : ℝ := max 0 (min v 3)

lemma cl_mem (v : ℝ) : 0 ≤ cl v ∧ cl v ≤ 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma cl_lip (u v : ℝ) : |cl u - cl v| ≤ |u - v| := by
  unfold cl
  rw [max_comm 0, max_comm 0]
  have h1 := abs_max_sub_max_le_abs (min u 3) (min v 3) 0
  have h2 := abs_min_sub_min_le_max u 3 v 3
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  exact h1.trans h2

lemma cl_le_abs (v : ℝ) : cl v ≤ |v| :=
  max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))

lemma cl_of_mem {v : ℝ} (h0 : 0 ≤ v) (h3 : v ≤ 3) : cl v = v := by
  unfold cl
  rw [min_eq_left h3, max_eq_right h0]

/-- Existence of the regular solution, for a density variable with `3 - W = O(x²)`. -/
theorem radau_exists {l : ℕ} {W : ℝ → ℝ} (hl : 2 ≤ l) (P : Profile W) {C : ℝ}
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, 3 - W x ≤ C * x ^ 2) : ∃ η, Radau l W η := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  set a : ℝ → ℝ := fun x => 3 - W x with ha
  have a0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ a x := fun x hx => sub_nonneg.2 (P.le x hx)
  have a3 : ∀ x ∈ Ioo (0 : ℝ) 1, a x ≤ 3 := fun x hx => by
    have := P.pos x hx
    simp only [ha]
    linarith
  have C0 : 0 ≤ C := by
    have h := hC (1 / 2) (by norm_num)
    have := a0 (1 / 2) (by norm_num)
    simp only [ha] at this
    nlinarith
  -- the right-hand side
  set F : ℝ → ℝ → ℝ := fun t v => 2 * ((l : ℝ) - 1) * a t + (2 * a t - cl v) * cl v with hF
  set G : (Ioo (0 : ℝ) 1 →ᵇ ℝ) → ℝ → ℝ := fun w t =>
    if h : t ∈ Ioo (0 : ℝ) 1 then F t (t ^ 2 * w ⟨t, h⟩) else 0 with hG
  have Gin : ∀ (w : Ioo (0 : ℝ) 1 →ᵇ ℝ) (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1),
      G w t = F t (t ^ 2 * w ⟨t, h⟩) := fun w t h => by simp only [hG, dite_eq_left h]
  have Gcont : ∀ w, ContinuousOn (G w) (Ioo 0 1) := by
    intro w
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (Ioo (0 : ℝ) 1).domRestrict (G w)
        = fun t => F t.1 (t.1 ^ 2 * w t) := funext fun t => Gin w t.1 t.2
    rw [e]
    have ac : Continuous fun t : Ioo (0 : ℝ) 1 => a t.1 :=
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_const.sub P.cont)
    have cc : Continuous fun t : Ioo (0 : ℝ) 1 => cl (t.1 ^ 2 * w t) :=
      continuous_const.max (((continuous_subtype_val.pow 2).mul w.continuous).min continuous_const)
    exact (continuous_const.mul ac).add (((continuous_const.mul ac).sub cc).mul cc)
  -- bounds
  have Gbound : ∀ w, ∀ t ∈ Ioo (0 : ℝ) 1,
      |G w t| ≤ (2 * ((l : ℝ) - 1) * C + 9 * ‖w‖) * t ^ 2 := by
    intro w t ht
    rw [Gin w t ht]
    have h1 := a0 t ht
    have h2 := a3 t ht
    have h3 : a t ≤ C * t ^ 2 := hC t ht
    have c := cl_mem (t ^ 2 * w ⟨t, ht⟩)
    have c' : cl (t ^ 2 * w ⟨t, ht⟩) ≤ t ^ 2 * ‖w‖ := by
      refine (cl_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (sq_nonneg t)
    have e1 : |2 * ((l : ℝ) - 1) * a t| ≤ 2 * (l - 1) * (C * t ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) h1)]
      exact mul_le_mul_of_nonneg_left h3 (by linarith)
    have e2 : |(2 * a t - cl (t ^ 2 * w ⟨t, ht⟩)) * cl (t ^ 2 * w ⟨t, ht⟩)|
        ≤ 9 * (t ^ 2 * ‖w‖) := by
      rw [abs_mul, abs_of_nonneg c.1]
      exact mul_le_mul (abs_le.2 ⟨by linarith [c.2], by linarith [c.1]⟩) c' c.1 (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  have Gdiff : ∀ w w', ∀ t ∈ Ioo (0 : ℝ) 1, |G w t - G w' t| ≤ 6 * dist w w' * t ^ 2 := by
    intro w w' t ht
    rw [Gin w t ht, Gin w' t ht]
    set u := cl (t ^ 2 * w ⟨t, ht⟩) with hu
    set v := cl (t ^ 2 * w' ⟨t, ht⟩) with hv
    have e : F t (t ^ 2 * w ⟨t, ht⟩) - F t (t ^ 2 * w' ⟨t, ht⟩) = (2 * a t - u - v) * (u - v) := by
      simp only [hF, ← hu, ← hv]
      ring
    have cu := cl_mem (t ^ 2 * w ⟨t, ht⟩)
    have cv := cl_mem (t ^ 2 * w' ⟨t, ht⟩)
    have duv : |u - v| ≤ t ^ 2 * dist w w' := by
      refine (cl_lip _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      rw [← Real.dist_eq]
      exact w.dist_coe_le_dist _
    rw [e, abs_mul]
    have h1 := a0 t ht
    have h2 := a3 t ht
    have : |2 * a t - u - v| ≤ 6 :=
      abs_le.2 ⟨by linarith [cu.2, cv.2], by linarith [cu.1, cv.1]⟩
    exact (mul_le_mul this duv (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  -- the integral operator
  have integ : ∀ w, ∀ x ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun t => t ^ (2 * l) * G w t) volume 0 x := by
    intro w x hx
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
    have sub : Ioc 0 x ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((((continuous_pow (2 * l)).continuousOn.mul (Gcont w)).mono sub).aestronglyMeasurable
        measurableSet_Ioc)
      (2 * ((l : ℝ) - 1) * C + 9 * ‖w‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have htI := sub ht
    have K0 : 0 ≤ 2 * ((l : ℝ) - 1) * C + 9 * ‖w‖ :=
      add_nonneg (mul_nonneg (by linarith) C0) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg htI.1.le _)]
    refine (mul_le_mul (pow_le_one₀ htI.1.le htI.2.le) ((Gbound w t htI).trans
      (mul_le_of_le_one_right K0 (pow_le_one₀ htI.1.le htI.2.le))) (abs_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul _))
  set Φ : (Ioo (0 : ℝ) 1 →ᵇ ℝ) → ℝ → ℝ := fun w x => ∫ t in (0 : ℝ)..x, t ^ (2 * l) * G w t
    with hΦ
  have Φd : ∀ w, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (Φ w) (x ^ (2 * l) * G w x) x := by
    intro w x hx
    have c : ContinuousOn (fun t => t ^ (2 * l) * G w t) (Ioo 0 1) :=
      (continuous_pow (2 * l)).continuousOn.mul (Gcont w)
    exact intervalIntegral.integral_hasDerivAt_right (integ w x hx)
      (c.stronglyMeasurableAtFilter isOpen_Ioo x hx) (c.continuousAt (isOpen_Ioo.mem_nhds hx))
  -- `∫₀ˣ t^(2l) t² = x^(2l+3)/(2l+3)`
  have mon : ∀ (K : ℝ) (f : ℝ → ℝ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ K * t ^ 2) →
      |∫ t in (0 : ℝ)..x, t ^ (2 * l) * f t| ≤ K * (x ^ (2 * l + 3) / (2 * l + 3)) := by
    intro K f x hx hf
    have val : (∫ t in (0 : ℝ)..x, K * t ^ (2 * l + 2)) = K * (x ^ (2 * l + 3) / (2 * l + 3)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      push_cast
      ring
    rw [← val, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1.le
      (Eventually.of_forall fun t ht => ?_)
      ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
    have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg htI.1.le _)]
    refine (mul_le_mul_of_nonneg_left (hf t htI) (pow_nonneg htI.1.le _)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have l3 : (0 : ℝ) < 2 * l + 3 := by positivity
  have quot : ∀ (K v x : ℝ), 0 < x → |v| ≤ K * (x ^ (2 * l + 3) / (2 * l + 3)) →
      |v / x ^ (2 * l + 3)| ≤ K / (2 * l + 3) := by
    intro K v x hx h
    have p : 0 < x ^ (2 * l + 3) := pow_pos hx _
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    exact h.trans (le_of_eq (by ring))
  have Tcont : ∀ w, Continuous fun x : Ioo (0 : ℝ) 1 => Φ w x.1 / x.1 ^ (2 * l + 3) := by
    intro w
    have c : ContinuousOn (fun x => Φ w x / x ^ (2 * l + 3)) (Ioo 0 1) := fun x hx =>
      ((Φd w x hx).continuousAt.div (continuous_pow _).continuousAt
        (pow_ne_zero _ hx.1.ne')).continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.1 c
  set T : (Ioo (0 : ℝ) 1 →ᵇ ℝ) → (Ioo (0 : ℝ) 1 →ᵇ ℝ) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ioo (0 : ℝ) 1 => Φ w x.1 / x.1 ^ (2 * l + 3)) (Tcont w)
      ((2 * ((l : ℝ) - 1) * C + 9 * ‖w‖) / (2 * l + 3))
      (fun x => by
        rw [Real.norm_eq_abs]
        exact quot _ _ _ x.2.1 (mon _ (G w) x.1 x.2 (Gbound w))) with hT
  have contr : ContractingWith (6 / 7) T := by
    refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    have d0 : (0 : ℝ) ≤ dist w w' := dist_nonneg
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    change dist (Φ w x.1 / x.1 ^ (2 * l + 3)) (Φ w' x.1 / x.1 ^ (2 * l + 3)) ≤ _
    have sub : Φ w x.1 - Φ w' x.1 = ∫ t in (0 : ℝ)..x.1, t ^ (2 * l) * (G w t - G w' t) := by
      rw [hΦ]
      dsimp only
      rw [← intervalIntegral.integral_sub (integ w x.1 x.2) (integ w' x.1 x.2)]
      simp only [mul_sub]
    rw [Real.dist_eq, div_sub_div_same, sub]
    refine (quot _ _ _ x.2.1 (mon _ (fun t => G w t - G w' t) x.1 x.2 (Gdiff w w'))).trans ?_
    push_cast
    rw [div_le_iff₀ l3]
    have : 6 / 7 * dist w w' * 7 ≤ 6 / 7 * dist w w' * (2 * l + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  set w := contr.fixedPoint T with hw
  have fix : T w = w := contr.fixedPoint_isFixedPt
  set y : ℝ → ℝ := fun x => Φ w x / x ^ (2 * l + 1) with hy
  have yw : ∀ x (hx : x ∈ Ioo (0 : ℝ) 1), y x = x ^ 2 * w ⟨x, hx⟩ := by
    intro x hx
    have h : Φ w x / x ^ (2 * l + 3) = w ⟨x, hx⟩ :=
      congrArg (fun f : Ioo (0 : ℝ) 1 →ᵇ ℝ => f ⟨x, hx⟩) fix
    have x0 : x ≠ 0 := hx.1.ne'
    rw [← h, hy]
    dsimp only
    rw [show x ^ (2 * l + 3) = x ^ (2 * l + 1) * x ^ 2 by rw [← pow_add]]
    field_simp
  have yd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y
      ((F x (y x) - (2 * l + 1) * y x) / x) x := by
    intro x hx
    have x0 : x ≠ 0 := hx.1.ne'
    have h := (Φd w x hx).fun_div (hasDerivAt_pow (2 * l + 1) x) (pow_ne_zero _ x0)
    refine h.congr_deriv ?_
    have e : G w x = F x (y x) := by rw [Gin w x hx, yw x hx]
    rw [e]
    simp only [hy, Nat.add_sub_cancel]
    rw [pow_succ x (2 * l)]
    push_cast
    field_simp
  have ylim : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun x : ℝ => x ^ 2 * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_pow_right two_ne_zero).mul_const ‖w‖
    refine squeeze_zero_norm' ?_ b
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with x hx
    rw [yw x hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (sq_nonneg x)
  have low : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ y x := by
    refine nonneg_of_increasing_when_neg yd ylim le_rfl (fun x hx h => ?_)
    have c : cl (y x) = 0 := by
      unfold cl
      exact max_eq_left ((min_le_left _ _).trans h.le)
    refine div_nonneg ?_ hx.1.le
    simp only [hF, c, mul_zero, add_zero]
    have h1 : 0 ≤ 2 * ((l : ℝ) - 1) * a x := mul_nonneg (by linarith) (a0 x hx)
    have h2 : (2 * (l : ℝ) + 1) * y x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    linarith
  have high : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ 3 - y x := by
    refine nonneg_of_increasing_when_neg (L := 3)
      (g' := fun x => -((F x (y x) - (2 * l + 1) * y x) / x))
      (fun x hx => (yd x hx).const_sub 3) (by simpa using ylim.const_sub 3) (by norm_num)
      (fun x hx h => ?_)
    have c : cl (y x) = 3 := by
      unfold cl
      rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
    rw [neg_nonneg]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hx.1.le
    simp only [hF, c]
    have h1 : ((l : ℝ) + 2) * a x ≤ (l + 2) * 3 :=
      mul_le_mul_of_nonneg_left (a3 x hx) (by positivity)
    have h2 : (2 * (l : ℝ) + 1) * 3 ≤ (2 * l + 1) * y x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨fun x => y x + ((l : ℝ) - 2), fun x hx => ?_, by simpa using ylim.add_const ((l : ℝ) - 2)⟩
  refine ((yd x hx).add_const _).congr_deriv ?_
  have c : cl (y x) = y x := cl_of_mem (low x hx) (by linarith [high x hx])
  congr 1
  simp only [hF, c, ha]
  ring

end Row7
