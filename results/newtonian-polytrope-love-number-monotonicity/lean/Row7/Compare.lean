import Row7.Structure

/-!
# Steps 2 and 3: the comparison at equal `U`, then at equal radius
-/

namespace Row7

open Set Filter Topology Asymptotics

/-- `s = 3 - U` as a function of `ξ`. -/
noncomputable def σ (n : ℝ) (θ θ' : ℝ → ℝ) (ξ : ℝ) : ℝ := 3 - U n θ θ' ξ

/-- The point of `(0, ξ₁)` at which `3 - U` takes the value `s`. -/
noncomputable def z (n ξ₁ : ℝ) (θ θ' : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn (σ n θ θ') (Ioo 0 ξ₁)

/-- `Q = n q` as a function of `s = 3 - U`. -/
noncomputable def Q (n ξ₁ : ℝ) (θ θ' : ℝ → ℝ) (s : ℝ) : ℝ := n * q θ θ' (z n ξ₁ θ θ' s)

namespace LaneEmden

variable {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ') (hn0 : 0 < n) (hn5 : n < 5)
include H hn0 hn5

omit hn0 hn5 in
lemma σ_deriv {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : HasDerivAt (σ n θ θ')
    (U n θ θ' ξ * (n * q θ θ' ξ - σ n θ θ' ξ) / ξ) ξ :=
  ((H.U_deriv h).const_sub 3).congr_deriv (by unfold σ; ring)

lemma Q_gt_σ {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : σ n θ θ' ξ < n * q θ θ' ξ := by
  have := H.F_gt hn0 hn5 ξ h
  unfold σ
  linarith

lemma σ_strictMono : StrictMonoOn (σ n θ θ') (Ioo 0 ξ₁) := fun _ ha _ hb hab =>
  sub_lt_sub_left ((H.U_lt_three hn0 hn5).1 ha hb hab) 3

lemma σ_mapsTo : MapsTo (σ n θ θ') (Ioo 0 ξ₁) (Ioo 0 3) := fun x hx => by
  have a := (H.U_lt_three hn0 hn5).2 x hx
  have b := H.U_pos hx
  exact ⟨by unfold σ; linarith, by unfold σ; linarith⟩

lemma σ_surj : SurjOn (σ n θ θ') (Ioo 0 ξ₁) (Ioo 0 3) := by
  intro s hs
  have h0 : Tendsto (σ n θ θ') (𝓝[>] 0) (𝓝 0) := by
    have := H.U_tendsto_centre.const_sub 3
    rwa [sub_self] at this
  have h1 : Tendsto (σ n θ θ') (𝓝[<] ξ₁) (𝓝 3) := by
    have := (H.U_tendsto_surface hn0).const_sub 3
    rwa [sub_zero] at this
  obtain ⟨a, ha, has⟩ := (H.near.and (h0.eventually_lt_const hs.1)).exists
  have e1 : ∀ᶠ x in 𝓝[<] ξ₁, x ∈ Ioo a ξ₁ := Ioo_mem_nhdsLT ha.2
  obtain ⟨b, hb, hbs⟩ := (e1.and (h1.eventually_const_lt hs.2)).exists
  have sub : Icc a b ⊆ Ioo 0 ξ₁ := fun y hy => ⟨lt_of_lt_of_le ha.1 hy.1, lt_of_le_of_lt hy.2 hb.2⟩
  obtain ⟨c, hc, hcs⟩ := intermediate_value_Icc hb.1.le
    (fun y hy => (H.σ_deriv (sub hy)).continuousAt.continuousWithinAt) ⟨has.le, hbs.le⟩
  exact ⟨c, sub hc, hcs⟩

lemma z_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) : z n ξ₁ θ θ' s ∈ Ioo 0 ξ₁ :=
  Function.invFunOn_mem (H.σ_surj hn0 hn5 hs)

lemma σ_z {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) : σ n θ θ' (z n ξ₁ θ θ' s) = s :=
  Function.invFunOn_eq (H.σ_surj hn0 hn5 hs)

lemma z_σ {ξ : ℝ} (h : ξ ∈ Ioo 0 ξ₁) : z n ξ₁ θ θ' (σ n θ θ' ξ) = ξ := by
  have hs := H.σ_mapsTo hn0 hn5 h
  exact (H.σ_strictMono hn0 hn5).injOn (H.z_mem hn0 hn5 hs) h (H.σ_z hn0 hn5 hs)

lemma z_strictMono : StrictMonoOn (z n ξ₁ θ θ') (Ioo 0 3) := by
  intro a ha b hb hab
  have := (H.σ_strictMono hn0 hn5).lt_iff_lt (H.z_mem hn0 hn5 ha) (H.z_mem hn0 hn5 hb)
  rw [H.σ_z hn0 hn5 ha, H.σ_z hn0 hn5 hb] at this
  exact this.1 hab

lemma z_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) :
    HasDerivAt (z n ξ₁ θ θ')
      (z n ξ₁ θ θ' s / ((3 - s) * (Q n ξ₁ θ θ' s - s))) s := by
  have hz := H.z_mem hn0 hn5 hs
  have himg : z n ξ₁ θ θ' '' Ioo 0 3 = Ioo 0 ξ₁ := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact H.z_mem hn0 hn5 ht
    · intro x hx
      exact ⟨_, H.σ_mapsTo hn0 hn5 hx, H.z_σ hn0 hn5 hx⟩
  have cont : ContinuousAt (z n ξ₁ θ θ') s :=
    (H.z_strictMono hn0 hn5).continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hs)
      (himg ▸ isOpen_Ioo.mem_nhds hz)
  have hU := H.U_pos hz
  have hgt := H.Q_gt_σ hn0 hn5 hz
  have hsz := H.σ_z hn0 hn5 hs
  have ne : U n θ θ' (z n ξ₁ θ θ' s)
      * (n * q θ θ' (z n ξ₁ θ θ' s) - σ n θ θ' (z n ξ₁ θ θ' s)) / z n ξ₁ θ θ' s ≠ 0 :=
    (div_pos (mul_pos hU (sub_pos.2 hgt)) hz.1).ne'
  have := (H.σ_deriv hz).of_local_left_inverse cont ne (by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using H.σ_z hn0 hn5 ht)
  refine this.congr_deriv ?_
  have hUs : U n θ θ' (z n ξ₁ θ θ' s) = 3 - s := by
    unfold σ at hsz
    linarith
  rw [inv_div, hUs, hsz]
  rfl

lemma Q_gt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) : s < Q n ξ₁ θ θ' s := by
  have := H.Q_gt_σ hn0 hn5 (H.z_mem hn0 hn5 hs)
  rwa [H.σ_z hn0 hn5 hs] at this

/-- Equation (2) of the source. -/
lemma Q_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) :
    HasDerivAt (Q n ξ₁ θ θ')
      (Q n ξ₁ θ θ' s * (3 - s - 1 + Q n ξ₁ θ θ' s / n) / ((3 - s) * (Q n ξ₁ θ θ' s - s))) s := by
  have hz := H.z_mem hn0 hn5 hs
  have := (HasDerivAt.comp s (H.q_deriv hz) (H.z_deriv hn0 hn5 hs)).const_mul n
  refine this.congr_deriv ?_
  have hUs : U n θ θ' (z n ξ₁ θ θ' s) = 3 - s := by
    have := H.σ_z hn0 hn5 hs
    unfold σ at this
    linarith
  have h1 : z n ξ₁ θ θ' s ≠ 0 := hz.1.ne'
  have h2 : (3 : ℝ) - s ≠ 0 := by have := hs.2; intro h; linarith
  have h3 : Q n ξ₁ θ θ' s - s ≠ 0 := (sub_pos.2 (H.Q_gt hn0 hn5 hs)).ne'
  have h4 : n ≠ 0 := hn0.ne'
  have e : q θ θ' (z n ξ₁ θ θ' s) = Q n ξ₁ θ θ' s / n := by
    unfold Q
    field_simp
  rw [hUs, e]
  field_simp

lemma z_tendsto_zero : Tendsto (z n ξ₁ θ θ') (𝓝[>] 0) (𝓝[>] 0) := by
  have mem : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 3 := Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [mem] with s hs using ha.trans (H.z_mem hn0 hn5 hs).1
    · have hm : min b ξ₁ / 2 ∈ Ioo 0 ξ₁ := by
        have := lt_min hb H.pos_radius
        exact ⟨by linarith, by linarith [min_le_right b ξ₁]⟩
      have hs := H.σ_mapsTo hn0 hn5 hm
      filter_upwards [Ioo_mem_nhdsGT hs.1] with s h
      have h' : s ∈ Ioo (0 : ℝ) 3 := ⟨h.1, h.2.trans hs.2⟩
      have := H.z_strictMono hn0 hn5 h' hs h.2
      rw [H.z_σ hn0 hn5 hm] at this
      linarith [min_le_left b ξ₁, lt_min hb H.pos_radius]
  · filter_upwards [mem] with s hs using (H.z_mem hn0 hn5 hs).1

/-- `Q = (5/3) s + (5/63)(5/n - 1) s² + o(s²)`. -/
lemma expQ : (fun s => Q n ξ₁ θ θ' s - (5 / 3 * s + 5 / 63 * (5 / n - 1) * s ^ 2))
    =o[𝓝[>] 0] fun s => s ^ 2 := by
  set c := 5 / 63 * (5 / n - 1) with hc
  set b := n * (19 * n - 25) / 1050 with hb
  have hσ : (fun x => σ n θ θ' x - (n * x ^ 2 / 5 - b * x ^ 4)) =o[𝓝[>] 0] fun x => x ^ 4 :=
    H.expU.neg_left.congr_left (fun x => by simp only [σ, hb]; ring)
  -- `σ / x² → n / 5`
  have ratio : Tendsto (fun x => σ n θ θ' x / x ^ 2) (𝓝[>] 0) (𝓝 (n / 5)) := by
    have h1 := (hσ.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))).tendsto_div_nhds_zero
    have h2 := ((tendsto_pow_right two_ne_zero).const_mul b).const_sub (n / 5)
    rw [mul_zero, sub_zero] at h2
    have := h1.add h2
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_pos_right] with x hx
    have : x ≠ 0 := hx.ne'
    field_simp
    ring
  have ne5 : n / 5 ≠ 0 := by positivity
  have x4 : (fun x : ℝ => x ^ 4) =O[𝓝[>] 0] fun x => σ n θ θ' x ^ 2 := by
    have h := ((ratio.inv₀ ne5).pow 2).isBigO_one ℝ
    have := h.mul (isBigO_refl (fun x => σ n θ θ' x ^ 2) (𝓝[>] 0))
    refine this.congr' ?_ (Eventually.of_forall fun x => one_mul _)
    filter_upwards [H.near] with x hx
    have h0 : x ≠ 0 := hx.1.ne'
    have : σ n θ θ' x ≠ 0 := (H.σ_mapsTo hn0 hn5 hx).1.ne'
    field_simp
  have sq : (fun x => σ n θ θ' x ^ 2 - (n * x ^ 2 / 5) ^ 2) =o[𝓝[>] 0] fun x => x ^ 4 := by
    have d : (fun x => σ n θ θ' x - n * x ^ 2 / 5) =o[𝓝[>] 0] fun x => x ^ 2 := by
      have h1 := hσ.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))
      have h2 : (fun x : ℝ => x ^ 4 * b) =o[𝓝[>] 0] fun x => x ^ 2 :=
        ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).mul_isBigO
          (isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
      exact (h1.sub h2).congr_left (fun x => by ring)
    have s : (fun x => σ n θ θ' x + n * x ^ 2 / 5) =O[𝓝[>] 0] fun x => x ^ 2 := by
      have a : (fun x : ℝ => n * x ^ 2 / 5) =O[𝓝[>] 0] fun x => x ^ 2 :=
        ((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).const_mul_left (n / 5)).congr_left
          (fun x => by ring)
      exact ((d.isBigO.add (a.const_mul_left 2))).congr_left (fun x => by ring)
    exact (d.mul_isBigO s).congr (fun x => by ring) (fun x => by ring)
  have main : (fun x => n * q θ θ' x - (5 / 3 * σ n θ θ' x + c * σ n θ θ' x ^ 2))
      =o[𝓝[>] 0] fun x => x ^ 4 := by
    have h1 := H.expq.const_mul_left n
    have h2 := hσ.const_mul_left (5 / 3)
    have h3 := sq.const_mul_left c
    refine ((h1.sub h2).sub h3).congr_left (fun x => ?_)
    have : n ≠ 0 := hn0.ne'
    simp only [hc, hb]
    field_simp
    ring
  have := (main.trans_isBigO x4).comp_tendsto (H.z_tendsto_zero hn0 hn5)
  refine this.congr' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num)] with s hs
    simp only [Function.comp_apply, H.σ_z hn0 hn5 hs, Q]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num)] with s hs
    simp only [Function.comp_apply, H.σ_z hn0 hn5 hs]

end LaneEmden

/-- Step 2: at equal `U`, `Q` falls strictly with the index. -/
theorem Q_lt {n m ξn ξm : ℝ} {θn θn' θm θm' : ℝ → ℝ}
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm')
    (hm0 : 0 < m) (hmn : m < n) (hn5 : n < 5) :
    ∀ s ∈ Ioo (0 : ℝ) 3, Q n ξn θn θn' s < Q m ξm θm θm' s := by
  have hn0 : 0 < n := hm0.trans hmn
  have hm5 : m < 5 := hmn.trans hn5
  intro s hs
  by_contra hcon
  set f : ℝ → ℝ := fun t => Q m ξm θm θm' t - Q n ξn θn θn' t with hf
  have fd : ∀ t ∈ Ioo (0 : ℝ) 3, HasDerivAt f
      (Q m ξm θm θm' t * (3 - t - 1 + Q m ξm θm θm' t / m) / ((3 - t) * (Q m ξm θm θm' t - t))
        - Q n ξn θn θn' t * (3 - t - 1 + Q n ξn θn θn' t / n)
          / ((3 - t) * (Q n ξn θn θn' t - t))) t := fun t ht =>
    (Hm.Q_deriv hm0 hm5 ht).fun_sub (Hn.Q_deriv hn0 hn5 ht)
  have near : ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
    set d := 5 / 63 * (5 / m - 1) - 5 / 63 * (5 / n - 1) with hd
    have dpos : 0 < d := by
      have : 5 / n < 5 / m := div_lt_div_of_pos_left (by norm_num) hm0 hmn
      rw [hd]
      linarith
    have h := (Hm.expQ hm0 hm5).sub (Hn.expQ hn0 hn5)
    filter_upwards [h.def (half_pos dpos), eventually_pos_right] with t ht ht0
    have t2 : 0 < t ^ 2 := pow_pos ht0 2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg t2.le, abs_le] at ht
    have : 0 < d / 2 * t ^ 2 := mul_pos (half_pos dpos) t2
    simp only [hf, hd] at ht this ⊢
    nlinarith [ht.1]
  obtain ⟨c, hc, hz, hpos⟩ := first_zero (f := f) (b := 3) (x₁ := s)
    (fun t ht => (fd t ht).continuousAt.continuousWithinAt) near hs
    (by simp only [hf]; linarith [not_lt.1 hcon])
  have hcI : c ∈ Ioo (0 : ℝ) 3 := ⟨hc.1, lt_of_le_of_lt hc.2 hs.2⟩
  have hd := deriv_nonpos_at_first_zero hc.1 (fd c hcI) hz hpos
  have e : Q m ξm θm θm' c = Q n ξn θn θn' c := sub_eq_zero.1 hz
  have hQ := Hn.Q_gt hn0 hn5 hcI
  rw [e] at hd
  set W := Q n ξn θn θn' c with hW
  have h1 : 0 < 3 - c := sub_pos.2 hcI.2
  have h2 : 0 < W - c := sub_pos.2 hQ
  have hW0 : 0 < W := hcI.1.trans hQ
  have key : W * (3 - c - 1 + W / m) / ((3 - c) * (W - c))
      - W * (3 - c - 1 + W / n) / ((3 - c) * (W - c))
      = W ^ 2 * (1 / m - 1 / n) / ((3 - c) * (W - c)) := by ring
  rw [key] at hd
  have : 0 < W ^ 2 * (1 / m - 1 / n) / ((3 - c) * (W - c)) :=
    div_pos (mul_pos (pow_pos hW0 2) (sub_pos.2 (one_div_lt_one_div_of_lt hm0 hmn)))
      (mul_pos h1 h2)
  linarith

/-- Step 3 for `0 < m < n < 5`: at the same fraction `x` of the radius, `U` falls with `n`. -/
theorem U_lt_of_pos {n m ξn ξm : ℝ} {θn θn' θm θm' : ℝ → ℝ}
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm')
    (hm0 : 0 < m) (hmn : m < n) (hn5 : n < 5) :
    ∀ x ∈ Ioo (0 : ℝ) 1, U n θn θn' (ξn * x) < U m θm θm' (ξm * x) := by
  have hn0 : 0 < n := hm0.trans hmn
  have hm5 : m < 5 := hmn.trans hn5
  intro x hx
  set g : ℝ → ℝ := fun s =>
    Real.log (z n ξn θn θn' s / ξn) - Real.log (z m ξm θm θm' s / ξm) with hg
  have gd : ∀ s ∈ Ioo (0 : ℝ) 3, HasDerivAt g
      (((3 - s) * (Q n ξn θn θn' s - s))⁻¹ - ((3 - s) * (Q m ξm θm θm' s - s))⁻¹) s := by
    intro s hs
    have one : ∀ {k ξk : ℝ} {φ φ' : ℝ → ℝ}, LaneEmden k ξk φ φ' → 0 < k → k < 5 →
        HasDerivAt (fun s => Real.log (z k ξk φ φ' s / ξk))
          ((3 - s) * (Q k ξk φ φ' s - s))⁻¹ s := by
      intro k ξk φ φ' Hk hk0 hk5
      have hz := Hk.z_mem hk0 hk5 hs
      have h1 : z k ξk φ φ' s ≠ 0 := hz.1.ne'
      have h2 : ξk ≠ 0 := Hk.pos_radius.ne'
      refine (((Hk.z_deriv hk0 hk5 hs).div_const ξk).log (div_ne_zero h1 h2)).congr_deriv ?_
      field_simp
    exact (one Hn hn0 hn5).fun_sub (one Hm hm0 hm5)
  have gmono : StrictMonoOn g (Ioo 0 3) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (gd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
    rw [interior_Ioo] at hs
    rw [(gd s hs).deriv]
    have a : 0 < (3 - s) * (Q n ξn θn θn' s - s) :=
      mul_pos (sub_pos.2 hs.2) (sub_pos.2 (Hn.Q_gt hn0 hn5 hs))
    have b : (3 - s) * (Q n ξn θn θn' s - s) < (3 - s) * (Q m ξm θm θm' s - s) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right (Q_lt Hn Hm hm0 hmn hn5 s hs) s) (sub_pos.2 hs.2)
    exact sub_pos.2 (inv_strictAnti₀ a b)
  -- `z / ξ₁ → 1` at the surface
  have surf : ∀ {k ξk : ℝ} {φ φ' : ℝ → ℝ}, LaneEmden k ξk φ φ' → 0 < k → k < 5 →
      Tendsto (fun s => Real.log (z k ξk φ φ' s / ξk)) (𝓝[<] 3) (𝓝 0) := by
    intro k ξk φ φ' Hk hk0 hk5
    have zl : Tendsto (z k ξk φ φ') (𝓝[<] 3) (𝓝 ξk) := by
      have mem : ∀ᶠ s : ℝ in 𝓝[<] 3, s ∈ Ioo (0 : ℝ) 3 := Ioo_mem_nhdsLT (by norm_num)
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have hm : (max a 0 + ξk) / 2 ∈ Ioo 0 ξk := by
          have := max_lt ha Hk.pos_radius
          exact ⟨by linarith [le_max_right a 0, Hk.pos_radius], by linarith⟩
        have hs := Hk.σ_mapsTo hk0 hk5 hm
        filter_upwards [Ioo_mem_nhdsLT hs.2] with s h
        have h' : s ∈ Ioo (0 : ℝ) 3 := ⟨hs.1.trans h.1, h.2⟩
        have := Hk.z_strictMono hk0 hk5 hs h' h.1
        rw [Hk.z_σ hk0 hk5 hm] at this
        linarith [le_max_left a 0, max_lt ha Hk.pos_radius]
      · filter_upwards [mem] with s hs using (Hk.z_mem hk0 hk5 hs).2.trans hb
    have := (zl.div_const ξk).log (by rw [div_self Hk.pos_radius.ne']; exact one_ne_zero)
    rwa [div_self Hk.pos_radius.ne', Real.log_one] at this
  have glim : Tendsto g (𝓝[<] 3) (𝓝 0) := by
    have := (surf Hn hn0 hn5).sub (surf Hm hm0 hm5)
    rwa [sub_zero] at this
  have gneg : ∀ s ∈ Ioo (0 : ℝ) 3, g s < 0 := by
    intro s hs
    have hm : (s + 3) / 2 ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : g ((s + 3) / 2) ≤ 0 := by
      refine ge_of_tendsto glim ?_
      filter_upwards [Ioo_mem_nhdsLT hm.2] with t ht
      exact (gmono hm ⟨hm.1.trans ht.1, ht.2⟩ ht.1).le
    exact lt_of_lt_of_le (gmono hs hm (by linarith [hs.2])) h1
  have hxm : ξm * x ∈ Ioo 0 ξm :=
    ⟨mul_pos Hm.pos_radius hx.1, mul_lt_of_lt_one_right Hm.pos_radius hx.2⟩
  have hxn : ξn * x ∈ Ioo 0 ξn :=
    ⟨mul_pos Hn.pos_radius hx.1, mul_lt_of_lt_one_right Hn.pos_radius hx.2⟩
  set s := σ m θm θm' (ξm * x) with hs
  have hsI : s ∈ Ioo (0 : ℝ) 3 := Hm.σ_mapsTo hm0 hm5 hxm
  have h := gneg s hsI
  have zm : z m ξm θm θm' s = ξm * x := Hm.z_σ hm0 hm5 hxm
  have zn := Hn.z_mem hn0 hn5 hsI
  simp only [hg, zm] at h
  rw [mul_div_cancel_left₀ x Hm.pos_radius.ne', sub_neg] at h
  have h2 : z n ξn θn θn' s / ξn < x :=
    (Real.log_lt_log_iff (div_pos zn.1 Hn.pos_radius) hx.1).1 h
  rw [div_lt_iff₀' Hn.pos_radius] at h2
  have := Hn.σ_strictMono hn0 hn5 zn hxn h2
  rw [Hn.σ_z hn0 hn5 hsI, hs] at this
  unfold σ at this
  linarith

/-- Step 3, including the uniform sphere: for `0 ≤ m < n < 5`, `U` falls strictly with `n`. -/
theorem U_lt {n m ξn ξm : ℝ} {θn θn' θm θm' : ℝ → ℝ}
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm')
    (hm0 : 0 ≤ m) (hmn : m < n) (hn5 : n < 5) :
    ∀ x ∈ Ioo (0 : ℝ) 1, U n θn θn' (ξn * x) < U m θm θm' (ξm * x) := by
  rcases hm0.lt_or_eq with h | h
  · exact U_lt_of_pos Hn Hm h hmn hn5
  · subst h
    intro x hx
    have hxm : ξm * x ∈ Ioo 0 ξm :=
      ⟨mul_pos Hm.pos_radius hx.1, mul_lt_of_lt_one_right Hm.pos_radius hx.2⟩
    have hxn : ξn * x ∈ Ioo 0 ξn :=
      ⟨mul_pos Hn.pos_radius hx.1, mul_lt_of_lt_one_right Hn.pos_radius hx.2⟩
    rw [LaneEmden.U_eq_three Hm _ hxm]
    exact (Hn.U_lt_three hmn hn5).2 _ hxn

end Row7
