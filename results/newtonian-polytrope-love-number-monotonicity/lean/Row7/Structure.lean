import Row7.Centre

/-!
# The homology variables `U`, `q` and Step 1 of the proof
-/

namespace Row7

open Set Filter Topology Asymptotics

/-- If `f` is positive near `0+` and not positive at `x₁`, it has a first zero. -/
lemma first_zero {f : ℝ → ℝ} {b x₁ : ℝ} (hf : ContinuousOn f (Ioo 0 b))
    (h0 : ∀ᶠ x in 𝓝[>] 0, 0 < f x) (h1 : x₁ ∈ Ioo 0 b) (hx : f x₁ ≤ 0) :
    ∃ c ∈ Ioc 0 x₁, f c = 0 ∧ ∀ y ∈ Ioo 0 c, 0 < f y := by
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h0
  have hδ0 : (0 : ℝ) < δ := hδ
  have pos : ∀ y ∈ Ioo 0 δ, 0 < f y := fun y hy => hsub hy
  have hx1δ : δ ≤ x₁ := by
    by_contra h
    exact absurd (pos x₁ ⟨h1.1, not_le.1 h⟩) (not_lt.2 hx)
  have hsubI : Icc (δ / 2) x₁ ⊆ Ioo 0 b := fun y hy =>
    ⟨lt_of_lt_of_le (by linarith) hy.1, lt_of_le_of_lt hy.2 h1.2⟩
  have hK : IsCompact (Icc (δ / 2) x₁ ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.mono hsubI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨c, hc, hmin⟩ := hK.exists_isLeast ⟨x₁, ⟨by linarith, le_rfl⟩, hx⟩
  have before : ∀ y ∈ Ioo 0 c, 0 < f y := by
    intro y hy
    by_cases h : y < δ
    · exact pos y ⟨hy.1, h⟩
    · by_contra hc'
      exact absurd (hmin ⟨⟨by linarith, hy.2.le.trans hc.1.2⟩, not_lt.1 hc'⟩) (not_le.2 hy.2)
  have hc0 : 0 < c := lt_of_lt_of_le (by linarith) hc.1.1
  refine ⟨c, ⟨hc0, hc.1.2⟩, le_antisymm hc.2 ?_, before⟩
  by_contra hneg
  have hneg' : f c < 0 := not_le.1 hneg
  have hsub2 : Icc (δ / 2) c ⊆ Ioo 0 b := fun y hy => hsubI ⟨hy.1, hy.2.trans hc.1.2⟩
  have := intermediate_value_Ioo' hc.1.1 (hf.mono hsub2)
    (show (0 : ℝ) ∈ Ioo (f c) (f (δ / 2)) from ⟨hneg', pos _ ⟨by linarith, by linarith⟩⟩)
  obtain ⟨z, hz, hfz⟩ := this
  exact absurd (before z ⟨lt_trans (by linarith) hz.1, hz.2⟩) (by rw [hfz]; exact lt_irrefl 0)

/-- At a zero approached through positive values from the left the derivative is `≤ 0`. -/
lemma deriv_nonpos_at_first_zero {f : ℝ → ℝ} {d c : ℝ} (hc : 0 < c) (hd : HasDerivAt f d c)
    (hz : f c = 0) (hpos : ∀ y ∈ Ioo 0 c, 0 < f y) : d ≤ 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hd)
  have h' : Tendsto (slope f c) (𝓝[<] c) (𝓝 d) :=
    h.mono_left (nhdsWithin_mono _ (fun y (hy : y < c) => ne_of_lt hy))
  refine le_of_tendsto h' ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with y hy
  rw [slope_def_field, hz, sub_zero]
  exact (div_neg_of_pos_of_neg (hpos y hy) (sub_neg.2 hy.2)).le

noncomputable def U (n : ℝ) (θ θ' : ℝ → ℝ) (ξ : ℝ) : ℝ := ξ * θ ξ ^ n / (-θ' ξ)

noncomputable def q (θ θ' : ℝ → ℝ) (ξ : ℝ) : ℝ := -(ξ * θ' ξ) / θ ξ

namespace LaneEmden

variable {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
include H

lemma U_pos {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : 0 < U n θ θ' ξ :=
  div_pos (mul_pos h.1 (Real.rpow_pos_of_pos (H.pos' h) n)) (neg_pos.2 (H.θ'_neg h))

lemma q_pos {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : 0 < q θ θ' ξ :=
  div_pos (neg_pos.2 (mul_neg_of_pos_of_neg h.1 (H.θ'_neg h))) (H.pos' h)

lemma U_deriv {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) :
    HasDerivAt (U n θ θ') (U n θ θ' ξ * (3 - U n θ θ' ξ - n * q θ θ' ξ) / ξ) ξ := by
  have h0 : ξ ≠ 0 := h.1.ne'
  have hθ : θ ξ ≠ 0 := (H.pos' h).ne'
  have hθ' : θ' ξ ≠ 0 := (H.θ'_neg h).ne
  have := ((hasDerivAt_id ξ).fun_mul
    ((H.deriv ξ h).rpow_const (p := n) (Or.inl hθ))).fun_div ((H.ode ξ h).fun_neg) (neg_ne_zero.2 hθ')
  refine this.congr_deriv ?_
  simp only [U, q, id]
  rw [Real.rpow_sub_one hθ]
  field_simp
  ring

lemma q_deriv {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) :
    HasDerivAt (q θ θ') (q θ θ' ξ * (U n θ θ' ξ - 1 + q θ θ' ξ) / ξ) ξ := by
  have h0 : ξ ≠ 0 := h.1.ne'
  have hθ : θ ξ ≠ 0 := (H.pos' h).ne'
  have hθ' : θ' ξ ≠ 0 := (H.θ'_neg h).ne
  have := (((hasDerivAt_id ξ).fun_mul (H.ode ξ h)).fun_neg).fun_div (H.deriv ξ h) hθ
  refine this.congr_deriv ?_
  simp only [U, q, id]
  field_simp
  ring

/-- `U = 3 - n ξ²/5 + b ξ⁴ + o(ξ⁴)`. -/
lemma expU : (fun x => U n θ θ' x - (3 - n * x ^ 2 / 5 + n * (19 * n - 25) / 1050 * x ^ 4))
    =o[𝓝[>] 0] fun x => x ^ 4 := by
  set e := n * (8 * n - 5) / 2520 with he
  set b := n * (19 * n - 25) / 1050 with hb
  set P : ℝ → ℝ := fun x => -θ' x / x with hP
  set Pp : ℝ → ℝ := fun x => 1 / 3 - n * x ^ 2 / 30 + e * x ^ 4 with hPp
  set V : ℝ → ℝ := fun x => 3 - n * x ^ 2 / 5 + b * x ^ 4 with hV
  have oP : (fun x => P x - Pp x) =o[𝓝[>] 0] fun x => x ^ 4 := H.expP4
  have Vlim : Tendsto V (𝓝[>] 0) (𝓝 3) := by
    have := ((((tendsto_pow_right two_ne_zero).const_mul n).div_const 5).const_sub 3).add
      ((tendsto_pow_right (k := 4) four_ne_zero).const_mul b)
    simpa using this
  have Plim : Tendsto P (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have a : Tendsto Pp (𝓝[>] 0) (𝓝 (1 / 3)) := by
      have := ((((tendsto_pow_right two_ne_zero).const_mul n).div_const 30).const_sub (1 / 3)).add
        ((tendsto_pow_right (k := 4) four_ne_zero).const_mul e)
      rw [hPp]
      simpa using this
    have d := oP.isBigO.trans_tendsto (tendsto_pow_right four_ne_zero)
    have := d.add a
    simpa using this
  have o1 : (fun x => (P x - Pp x) * V x) =o[𝓝[>] 0] fun x => x ^ 4 :=
    (oP.mul_isBigO (Vlim.isBigO_one ℝ)).congr_right (fun x => mul_one _)
  have o2 : (fun x : ℝ => -(x ^ 6 * (-n * b / 30 - n * e / 5)) - x ^ 8 * (e * b))
      =o[𝓝[>] 0] fun x => x ^ 4 :=
    (((isLittleO_pow_right (k := 4) (m := 6) (by norm_num)).mul_isBigO
      (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)).neg_left.sub
    (((isLittleO_pow_right (k := 4) (m := 8) (by norm_num)).mul_isBigO
      (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _))
  have num := (H.expT4.sub o1).add o2
  have inv : (fun x => (P x)⁻¹) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    (Plim.inv₀ (by norm_num)).isBigO_one ℝ
  have := inv.mul_isLittleO num
  have this' := this.congr_right (g₂ := fun x : ℝ => x ^ 4) (fun x => one_mul _)
  refine this'.congr' ?_ EventuallyEq.rfl
  filter_upwards [H.near] with x hx
  have h0 : x ≠ 0 := hx.1.ne'
  have hθ' : θ' x ≠ 0 := (H.θ'_neg hx).ne
  have hPx : P x ≠ 0 := div_ne_zero (neg_ne_zero.2 hθ') h0
  have hU : U n θ θ' x = θ x ^ n / P x := by
    simp only [U, hP]
    field_simp
  rw [hU]
  have key : θ x ^ n - (1 - n * x ^ 2 / 6 + n * (8 * n - 5) / 360 * x ^ 4) - (P x - Pp x) * V x
      + (-(x ^ 6 * (-n * b / 30 - n * e / 5)) - x ^ 8 * (e * b)) = θ x ^ n - P x * V x := by
    simp only [hPp, hV, he, hb]
    ring
  rw [key]
  simp only [hV]
  field_simp

/-- `q = ξ²/3 + a ξ⁴ + o(ξ⁴)`. -/
lemma expq : (fun x => q θ θ' x - (x ^ 2 / 3 + (5 - 3 * n) / 90 * x ^ 4))
    =o[𝓝[>] 0] fun x => x ^ 4 := by
  set a := (5 - 3 * n) / 90 with ha
  set P : ℝ → ℝ := fun x => -θ' x / x with hP
  set V : ℝ → ℝ := fun x => x ^ 2 / 3 + a * x ^ 4 with hV
  have oP : (fun x => P x - (1 / 3 - n * x ^ 2 / 30)) =o[𝓝[>] 0] fun x => x ^ 2 := by
    have h1 := H.expP4.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))
    have h2 : (fun x : ℝ => x ^ 4 * (n * (8 * n - 5) / 2520)) =o[𝓝[>] 0] fun x => x ^ 2 :=
      ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).mul_isBigO
        (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
    exact (h1.add h2).congr_left (fun x => by simp only [hP]; ring)
  have o1 : (fun x => x ^ 2 * (P x - (1 / 3 - n * x ^ 2 / 30))) =o[𝓝[>] 0] fun x => x ^ 4 :=
    ((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).mul_isLittleO oP).congr_right (fun x => by ring)
  have Vb : V =O[𝓝[>] 0] fun x => x ^ 2 :=
    (((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).const_mul_left (1 / 3)).congr_left
      (fun x => by ring)).add
      ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).isBigO.const_mul_left a)
  have o2 : (fun x => (θ x - (1 - x ^ 2 / 6)) * V x) =o[𝓝[>] 0] fun x => x ^ 4 :=
    (H.expθ2.mul_isBigO Vb).congr_right (fun x => by ring)
  have o3 : (fun x : ℝ => x ^ 6 * (a / 6)) =o[𝓝[>] 0] fun x => x ^ 4 :=
    ((isLittleO_pow_right (k := 4) (m := 6) (by norm_num)).mul_isBigO
      (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
  have num := (o1.sub o2).add o3
  have inv : (fun x => (θ x)⁻¹) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    (H.tendsto_θ.inv₀ one_ne_zero).isBigO_one ℝ
  have this' := (inv.mul_isLittleO num).congr_right (g₂ := fun x : ℝ => x ^ 4) (fun x => one_mul _)
  refine this'.congr' ?_ EventuallyEq.rfl
  filter_upwards [H.near] with x hx
  have h0 : x ≠ 0 := hx.1.ne'
  have hθ : θ x ≠ 0 := (H.pos' hx).ne'
  have hq : q θ θ' x = x ^ 2 * P x / θ x := by
    simp only [q, hP]
    field_simp
  have key : x ^ 2 * (P x - (1 / 3 - n * x ^ 2 / 30)) - (θ x - (1 - x ^ 2 / 6)) * V x
      + x ^ 6 * (a / 6) = x ^ 2 * P x - θ x * V x := by
    simp only [hV, ha]
    ring
  rw [key, hq]
  field_simp
  ring

lemma U_tendsto_centre : Tendsto (U n θ θ') (𝓝[>] 0) (𝓝 3) := by
  have d := H.expU.isBigO.trans_tendsto (tendsto_pow_right four_ne_zero)
  have a := ((((tendsto_pow_right two_ne_zero).const_mul n).div_const 5).const_sub 3).add
    ((tendsto_pow_right (k := 4) four_ne_zero).const_mul (n * (19 * n - 25) / 1050))
  have := d.add a
  simpa using this

/-- A combination `U + c q - 3` with positive leading coefficient is positive near the centre. -/
lemma comb_near (c : ℝ) (hc : 0 < c / 3 - n / 5) :
    ∀ᶠ x in 𝓝[>] 0, 0 < U n θ θ' x + c * q θ θ' x - 3 := by
  have hU : (fun x => U n θ θ' x - (3 - n * x ^ 2 / 5)) =o[𝓝[>] 0] fun x => x ^ 2 := by
    have h1 := H.expU.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))
    have h2 : (fun x : ℝ => x ^ 4 * (n * (19 * n - 25) / 1050)) =o[𝓝[>] 0] fun x => x ^ 2 :=
      ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).mul_isBigO
        (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
    exact (h1.add h2).congr_left (fun x => by ring)
  have hq : (fun x => q θ θ' x - x ^ 2 / 3) =o[𝓝[>] 0] fun x => x ^ 2 := by
    have h1 := H.expq.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))
    have h2 : (fun x : ℝ => x ^ 4 * ((5 - 3 * n) / 90)) =o[𝓝[>] 0] fun x => x ^ 2 :=
      ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).mul_isBigO
        (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
    exact (h1.add h2).congr_left (fun x => by ring)
  have h := hU.add (hq.const_mul_left c)
  filter_upwards [h.def (half_pos hc), eventually_pos_right] with x hx hx0
  have x2 : 0 < x ^ 2 := pow_pos hx0 2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg x2.le, abs_le] at hx
  have : 0 < (c / 3 - n / 5) / 2 * x ^ 2 := mul_pos (half_pos hc) x2
  nlinarith [hx.1]

/-- Step 1(a): `U + 3q > 3`. -/
lemma E_gt (hn5 : n < 5) : ∀ ξ ∈ Ioo 0 ξ₁, 3 < U n θ θ' ξ + 3 * q θ θ' ξ := by
  intro x hx
  by_contra hcon
  set f : ℝ → ℝ := fun y => U n θ θ' y + 3 * q θ θ' y - 3 with hf
  have fd : ∀ y ∈ Ioo 0 ξ₁, HasDerivAt f
      (U n θ θ' y * (3 - U n θ θ' y - n * q θ θ' y) / y
        + 3 * (q θ θ' y * (U n θ θ' y - 1 + q θ θ' y) / y)) y := fun y hy =>
    ((H.U_deriv hy).fun_add ((H.q_deriv hy).const_mul 3)).sub_const 3
  obtain ⟨c, hc, hz, hpos⟩ := first_zero (f := f) (b := ξ₁) (x₁ := x)
    (fun y hy => (fd y hy).continuousAt.continuousWithinAt)
    (H.comb_near 3 (by linarith)) hx (by simp only [hf]; linarith [not_lt.1 hcon])
  have hcI : c ∈ Ioo 0 ξ₁ := ⟨hc.1, lt_of_le_of_lt hc.2 hx.2⟩
  have hd := deriv_nonpos_at_first_zero hc.1 (fd c hcI) hz hpos
  have hU := H.U_pos hcI
  have hq := H.q_pos hcI
  have e : U n θ θ' c = 3 - 3 * q θ θ' c := by simp only [hf] at hz; linarith
  have hq1 : q θ θ' c < 1 := by linarith
  have key : U n θ θ' c * (3 - U n θ θ' c - n * q θ θ' c) / c
      + 3 * (q θ θ' c * (U n θ θ' c - 1 + q θ θ' c) / c)
      = 3 * q θ θ' c * (1 - q θ θ' c) * (5 - n) / c := by
    rw [e]; ring
  rw [key] at hd
  have : 0 < 3 * q θ θ' c * (1 - q θ θ' c) * (5 - n) / c :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hc.1
  linarith

/-- Step 1(b),(c): for `0 < n < 5`, `U + n q > 3`. -/
lemma F_gt (hn0 : 0 < n) (hn5 : n < 5) : ∀ ξ ∈ Ioo 0 ξ₁, 3 < U n θ θ' ξ + n * q θ θ' ξ := by
  intro x hx
  by_cases h3 : 3 ≤ n
  · have := H.E_gt hn5 x hx
    have := mul_le_mul_of_nonneg_right h3 (H.q_pos hx).le
    linarith
  by_contra hcon
  set f : ℝ → ℝ := fun y => U n θ θ' y + n * q θ θ' y - 3 with hf
  have fd : ∀ y ∈ Ioo 0 ξ₁, HasDerivAt f
      (U n θ θ' y * (3 - U n θ θ' y - n * q θ θ' y) / y
        + n * (q θ θ' y * (U n θ θ' y - 1 + q θ θ' y) / y)) y := fun y hy =>
    ((H.U_deriv hy).fun_add ((H.q_deriv hy).const_mul n)).sub_const 3
  obtain ⟨c, hc, hz, hpos⟩ := first_zero (f := f) (b := ξ₁) (x₁ := x)
    (fun y hy => (fd y hy).continuousAt.continuousWithinAt)
    (H.comb_near n (by linarith)) hx (by simp only [hf]; linarith [not_lt.1 hcon])
  have hcI : c ∈ Ioo 0 ξ₁ := ⟨hc.1, lt_of_le_of_lt hc.2 hx.2⟩
  have hd := deriv_nonpos_at_first_zero hc.1 (fd c hcI) hz hpos
  have hU := H.U_pos hcI
  have hq := H.q_pos hcI
  have e : U n θ θ' c = 3 - n * q θ θ' c := by simp only [hf] at hz; linarith
  have key : U n θ θ' c * (3 - U n θ θ' c - n * q θ θ' c) / c
      + n * (q θ θ' c * (U n θ θ' c - 1 + q θ θ' c) / c)
      = n * q θ θ' c * (2 - (n - 1) * q θ θ' c) / c := by
    rw [e]; ring
  rw [key] at hd
  have h2 : 2 ≤ (n - 1) * q θ θ' c := by
    by_contra h
    have : 0 < n * q θ θ' c * (2 - (n - 1) * q θ θ' c) / c :=
      div_pos (mul_pos (mul_pos hn0 hq) (by linarith [not_le.1 h])) hc.1
    linarith
  have h4 : 1 < n := by
    by_contra h
    have : (n - 1) * q θ θ' c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) hq.le
    linarith
  have h5 : n * q θ θ' c < 3 := by linarith
  have h6 : 2 * n ≤ (n - 1) * (n * q θ θ' c) := by
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  have h7 : (n - 1) * (n * q θ θ' c) < (n - 1) * 3 := mul_lt_mul_of_pos_left h5 (by linarith)
  exact h3 (by linarith)

omit H in
/-- For `n = 0` the variable `U` is identically `3`. -/
lemma U_eq_three (H0 : LaneEmden 0 ξ₁ θ θ') : ∀ ξ ∈ Ioo 0 ξ₁, U 0 θ θ' ξ = 3 := by
  intro x hx
  set f : ℝ → ℝ := fun y => y ^ 2 * θ' y + y ^ 3 / 3 with hf
  have fd : ∀ y ∈ Ioo 0 ξ₁, HasDerivAt f 0 y := by
    intro y hy
    refine ((H0.flux_deriv hy).fun_add ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv ?_
    rw [Real.rpow_zero]
    push_cast
    ring
  have flim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := H0.flux_tendsto.add ((tendsto_pow_right (k := 3) three_ne_zero).div_const 3)
    simpa using this
  have const : ∀ y ∈ Ioo 0 ξ₁, f y = f x := fun y hy =>
    (convex_Ioo (0 : ℝ) ξ₁).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (fd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (fd z hz).hasFDerivAt.fderiv]
        simp) hy hx
  have : f x = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) flim
    filter_upwards [H0.near] with y hy using (const y hy).symm
  have h0 : x ≠ 0 := hx.1.ne'
  have e : -θ' x = x / 3 := by
    have h2 : x ^ 2 * (θ' x + x / 3) = 0 := by
      simp only [hf] at this
      linear_combination this
    have := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 h0)
    linarith
  unfold U
  rw [Real.rpow_zero, e]
  field_simp

lemma U_lt_three (hn0 : 0 < n) (hn5 : n < 5) :
    StrictAntiOn (U n θ θ') (Ioo 0 ξ₁) ∧ ∀ ξ ∈ Ioo 0 ξ₁, U n θ θ' ξ < 3 := by
  have anti : StrictAntiOn (U n θ θ') (Ioo 0 ξ₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun x hx => (H.U_deriv hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ioo] at hx
    rw [(H.U_deriv hx).deriv]
    have := H.F_gt hn0 hn5 x hx
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (H.U_pos hx) (by linarith)) hx.1
  refine ⟨anti, fun x hx => ?_⟩
  have hm : x / 2 ∈ Ioo 0 ξ₁ := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have h1 : U n θ θ' (x / 2) ≤ 3 := by
    refine ge_of_tendsto H.U_tendsto_centre ?_
    filter_upwards [Ioo_mem_nhdsGT hm.1] with y hy
    exact (anti ⟨hy.1, hy.2.trans hm.2⟩ hm hy.2).le
  exact lt_of_lt_of_le (anti hm hx (by linarith [hx.1])) h1

lemma U_tendsto_surface (hn0 : 0 < n) : Tendsto (U n θ θ') (𝓝[<] ξ₁) (𝓝 0) := by
  obtain ⟨L, hL, hlim⟩ := H.surface_slope hn0.le
  have a : Tendsto (fun x => x * θ x ^ n) (𝓝[<] ξ₁) (𝓝 (ξ₁ * 0 ^ n)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul (H.tendsto_surface.rpow_const (Or.inr hn0.le))
  rw [Real.zero_rpow hn0.ne', mul_zero] at a
  have := a.div hlim.neg (neg_ne_zero.2 hL.ne)
  rw [zero_div] at this
  exact this

end LaneEmden

end Row7
