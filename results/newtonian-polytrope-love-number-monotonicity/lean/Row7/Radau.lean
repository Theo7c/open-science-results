import Row7.Structure

/-!
# Step 4: Radau's equation, for any density variable `W` with `0 < W ≤ 3` and `W → 3` at the centre
-/

namespace Row7

open Set Filter Topology

/-- `η` solves Radau's equation `x η' = l(l+1) - η(η-1) - 2 W (η+1)` on `(0,1)` and is the
solution regular at the centre: `η → l - 2` as `x → 0+`. -/
structure Radau (l : ℕ) (W η : ℝ → ℝ) : Prop where
  ode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt η
    (((l : ℝ) * (l + 1) - η x * (η x - 1) - 2 * W x * (η x + 1)) / x) x
  centre : Tendsto η (𝓝[>] 0) (𝓝 ((l : ℝ) - 2))

/-- The surface value `η(1)`, the limit from inside. -/
noncomputable def surf (η : ℝ → ℝ) : ℝ := limUnder (𝓝[<] 1) η

/-- The apsidal constant `k_l = (l+1-η(1)) / (2 (l+η(1)))`. -/
noncomputable def apsidal (l : ℕ) (η : ℝ → ℝ) : ℝ :=
  ((l : ℝ) + 1 - surf η) / (2 * ((l : ℝ) + surf η))

/-- The density variable of a background: what is needed of it in Step 4. -/
structure Profile (W : ℝ → ℝ) : Prop where
  cont : ContinuousOn W (Ioo 0 1)
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < W x
  le : ∀ x ∈ Ioo (0 : ℝ) 1, W x ≤ 3
  centre : Tendsto W (𝓝[>] 0) (𝓝 3)

lemma weighted_deriv {d : ℝ → ℝ} {d' x K : ℝ} (hx : 0 < x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun y => d y * y ^ K) (x ^ (K - 1) * (K * d x + x * d')) x := by
  refine (hd.fun_mul (Real.hasDerivAt_rpow_const (p := K) (Or.inl hx.ne'))).congr_deriv ?_
  have : x ^ K = x ^ (K - 1) * x := by
    rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']
  rw [this]
  ring

/-- Comparison for `x d' = -A d + S` with `S ≥ 0`, `A → L > 0` and `d → 0` at the centre. -/
lemma nonneg_of_linear {d A S : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt d ((-(A x) * d x + S x) / x) x)
    (hA : ContinuousOn A (Ioo 0 1)) (hS : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ S x)
    (hAl : Tendsto A (𝓝[>] 0) (𝓝 L)) (hL : 0 < L) (hd0 : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ d x := by
  intro x₁ hx₁
  by_contra hcon
  have hneg : d x₁ < 0 := not_le.1 hcon
  have dc : ContinuousOn d (Ioo 0 1) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  by_cases hex : ∃ c₀ ∈ Ioo 0 x₁, 0 ≤ d c₀
  · obtain ⟨c₀, hc₀, hdc₀⟩ := hex
    have sub : Icc c₀ x₁ ⊆ Ioo 0 1 := fun y hy =>
      ⟨lt_of_lt_of_le hc₀.1 hy.1, lt_of_le_of_lt hy.2 hx₁.2⟩
    have hK : IsCompact (Icc c₀ x₁ ∩ d ⁻¹' Ici 0) :=
      isCompact_Icc.of_isClosed_subset
        ((dc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨c, hc, hmax⟩ := hK.exists_isGreatest ⟨c₀, ⟨le_rfl, hc₀.2.le⟩, hdc₀⟩
    have hcx : c < x₁ := lt_of_le_of_ne hc.1.2 (fun h => by
      have : (0 : ℝ) ≤ d c := hc.2
      rw [h] at this
      linarith)
    have sub2 : Icc c x₁ ⊆ Ioo 0 1 := fun y hy => sub ⟨hc.1.1.trans hy.1, hy.2⟩
    have after : ∀ y ∈ Ioc c x₁, d y < 0 := by
      intro y hy
      by_contra h
      exact absurd (hmax ⟨⟨hc.1.1.trans hy.1.le, hy.2⟩, not_lt.1 h⟩) (not_le.2 hy.1)
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hcx.le) (hA.mono sub2)
    set K := A a with hK'
    have vd : ∀ y ∈ Icc c x₁, HasDerivAt (fun y => d y * y ^ K)
        (y ^ (K - 1) * (K * d y + y * ((-(A y) * d y + S y) / y))) y := fun y hy =>
      weighted_deriv (sub2 hy).1 (hd y (sub2 hy))
    have mono : MonotoneOn (fun y => d y * y ^ K) (Icc c x₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (vd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (vd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      have hyI := interior_subset hy
      rw [interior_Icc] at hy
      rw [(vd y hyI).deriv]
      have y0 : 0 < y := (sub2 hyI).1
      refine mul_nonneg (Real.rpow_nonneg y0.le _) ?_
      rw [mul_div_cancel₀ _ y0.ne']
      have h1 : K ≤ A y := hmin hyI
      have h2 : d y < 0 := after y ⟨hy.1, hy.2.le⟩
      have h3 := hS y (sub2 hyI)
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h2.le)]
    have := mono (left_mem_Icc.2 hcx.le) (right_mem_Icc.2 hcx.le) hcx.le
    have c0 : 0 < c := (sub2 (left_mem_Icc.2 hcx.le)).1
    have l : 0 ≤ d c * c ^ K := mul_nonneg hc.2 (Real.rpow_nonneg c0.le _)
    have r : d x₁ * x₁ ^ K < 0 := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hx₁.1 _)
    simp only at this
    linarith
  · have allneg : ∀ y ∈ Ioc 0 x₁, d y < 0 := by
      intro y hy
      rcases hy.2.lt_or_eq with h | h
      · by_contra h'
        exact hex ⟨y, ⟨hy.1, h⟩, not_lt.1 h'⟩
      · rw [h]; exact hneg
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      (hAl.eventually_const_lt hL)
    have hδ0 : (0 : ℝ) < δ := hδ
    set r := min x₁ (δ / 2) with hr
    have r0 : 0 < r := lt_min hx₁.1 (half_pos hδ0)
    have r1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) hx₁.2
    have sub : Ioc 0 r ⊆ Ioo 0 1 := fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 r1⟩
    have mono : MonotoneOn d (Ioc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (dc.mono sub)
        (fun y hy => (hd y (sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      rw [interior_Ioc] at hy
      have yI : y ∈ Ioc 0 r := ⟨hy.1, hy.2.le⟩
      rw [(hd y (sub yI)).deriv]
      have Apos : 0 < A y :=
        hsub ⟨hy.1, lt_of_lt_of_le hy.2 ((min_le_right _ _).trans (by linarith))⟩
      have dneg := allneg y ⟨hy.1, hy.2.le.trans (min_le_left _ _)⟩
      have := hS y (sub yI)
      refine div_nonneg ?_ hy.1.le
      nlinarith [mul_nonneg Apos.le (neg_nonneg.2 dneg.le)]
    have : 0 ≤ d r := by
      refine le_of_tendsto hd0 ?_
      filter_upwards [Ioo_mem_nhdsGT r0] with y hy
      exact mono ⟨hy.1, hy.2.le⟩ (right_mem_Ioc.2 r0) hy.2.le
    exact absurd (allneg r ⟨r0, min_le_left _ _⟩) (not_lt.2 this)

namespace Radau

variable {l : ℕ} {W η : ℝ → ℝ} (R : Radau l W η) (P : Profile W) (hl : 2 ≤ l)
include R P hl

omit P hl in
lemma cont : ContinuousOn η (Ioo 0 1) := fun x hx => (R.ode x hx).continuousAt.continuousWithinAt

lemma lower : ∀ x ∈ Ioo (0 : ℝ) 1, (l : ℝ) - 2 ≤ η x := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have key := nonneg_of_linear (d := fun x => η x - (l - 2))
    (A := fun x => η x + l - 3 + 2 * W x) (S := fun x => 2 * (3 - W x) * (l - 1))
    (L := 2 * l + 1)
    (fun x hx => ((R.ode x hx).sub_const _).congr_deriv (by ring))
    (((R.cont.add continuousOn_const).sub continuousOn_const).add (continuousOn_const.mul P.cont))
    (fun x hx => mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (P.le x hx)))
      (by linarith))
    (by
      have := ((R.centre.add_const (l : ℝ)).sub_const 3).add (P.centre.const_mul 2)
      rwa [show (l : ℝ) - 2 + l - 3 + 2 * 3 = 2 * l + 1 by ring] at this)
    (by positivity)
    (by simpa using R.centre.sub_const ((l : ℝ) - 2))
  intro x hx
  have := key x hx
  linarith

omit hl in
lemma upper : ∀ x ∈ Ioo (0 : ℝ) 1, η x < (l : ℝ) + 1 := by
  intro x hx
  by_contra hcon
  have fd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => (l : ℝ) + 1 - η y)
      (-(((l : ℝ) * (l + 1) - η y * (η y - 1) - 2 * W y * (η y + 1)) / y)) y := fun y hy =>
    (R.ode y hy).const_sub _
  obtain ⟨c, hc, hz, hpos⟩ := first_zero (f := fun y => (l : ℝ) + 1 - η y) (b := 1) (x₁ := x)
    (fun y hy => (fd y hy).continuousAt.continuousWithinAt)
    (by
      have := R.centre.const_sub ((l : ℝ) + 1)
      rw [show (l : ℝ) + 1 - (l - 2) = 3 by ring] at this
      exact this.eventually_const_lt (by norm_num))
    hx (by linarith [not_lt.1 hcon])
  have hcI : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, lt_of_le_of_lt hc.2 hx.2⟩
  have hd := deriv_nonpos_at_first_zero hc.1 (fd c hcI) hz hpos
  have e : η c = l + 1 := by linarith
  have key : -(((l : ℝ) * (l + 1) - η c * (η c - 1) - 2 * W c * (η c + 1)) / c)
      = 2 * W c * (l + 2) / c := by
    rw [e]; ring
  rw [key] at hd
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have : 0 < 2 * W c * ((l : ℝ) + 2) / c :=
    div_pos (mul_pos (mul_pos two_pos (P.pos c hcI)) (by linarith)) hc.1
  linarith

/-- `η` has a limit at the surface, and `surf η` is that limit. -/
lemma tendsto_surf : Tendsto η (𝓝[<] 1) (𝓝 (surf η)) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  set M : ℝ := 2 * ((l : ℝ) * (l + 1) + (l + 1) * (l + 1) + 6 * (l + 2)) with hM
  have M0 : 0 ≤ M := by positivity
  set g : ℝ → ℝ := fun x => η x + M * x with hg
  have sub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
  have gd : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt g
      (((l : ℝ) * (l + 1) - η x * (η x - 1) - 2 * W x * (η x + 1)) / x + M) x := by
    intro x hx
    have := (R.ode x (sub hx)).fun_add ((hasDerivAt_id x).const_mul M)
    rw [mul_one] at this
    exact this
  have mono : MonotoneOn g (Ioo (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (gd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (gd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioo] at hx
    rw [(gd x hx).deriv]
    have x0 : 0 < x := by linarith [hx.1]
    have a := R.lower P hl x (sub hx)
    have b := R.upper P x (sub hx)
    have c := P.pos x (sub hx)
    have d := P.le x (sub hx)
    have e0 : 0 ≤ η x := by linarith
    have e1 : η x * (η x - 1) ≤ (l + 1) * (l + 1) := by
      have h := mul_le_mul b.le b.le e0 (by linarith : (0 : ℝ) ≤ l + 1)
      nlinarith
    have e2 : W x * (η x + 1) ≤ 3 * (l + 2) :=
      mul_le_mul d (by linarith) (by linarith) (by norm_num)
    have num : -(M / 2) ≤ (l : ℝ) * (l + 1) - η x * (η x - 1) - 2 * W x * (η x + 1) := by
      have : (0 : ℝ) ≤ l * (l + 1) := by positivity
      rw [hM]
      nlinarith [e1, e2]
    have : -M ≤ ((l : ℝ) * (l + 1) - η x * (η x - 1) - 2 * W x * (η x + 1)) / x := by
      rw [le_div_iff₀ x0]
      have : M / 2 ≤ M * x := by
        have := mul_le_mul_of_nonneg_left hx.1.le M0
        linarith
      linarith
    linarith
  have bdd : BddAbove (g '' Ioo (1 / 2 : ℝ) 1) := by
    refine ⟨(l + 1) + M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have a := R.upper P x (sub hx)
    have b : M * x ≤ M := mul_le_of_le_one_right M0 hx.2.le
    simp only [hg]
    linarith
  have glim := mono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 (by norm_num)) bdd
  have lin : Tendsto (fun x => M * x) (𝓝[<] (1 : ℝ)) (𝓝 (M * 1)) :=
    ((continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
  have : Tendsto η (𝓝[<] 1) (𝓝 (sSup (g '' Ioo (1 / 2 : ℝ) 1) - M * 1)) :=
    (glim.sub lin).congr (fun x => by simp [hg])
  exact tendsto_nhds_limUnder ⟨_, this⟩

lemma surf_mem : surf η ∈ Icc ((l : ℝ) - 2) (l + 1) := by
  have h := R.tendsto_surf P hl
  have mem : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  refine ⟨ge_of_tendsto h ?_, le_of_tendsto h ?_⟩
  · filter_upwards [mem] with x hx using R.lower P hl x hx
  · filter_upwards [mem] with x hx using (R.upper P x hx).le

end Radau

/-- Step 4: a strictly smaller density variable gives a strictly smaller apsidal constant. -/
theorem apsidal_lt {l : ℕ} {Wn Wm ηn ηm : ℝ → ℝ} (hl : 2 ≤ l)
    (Pn : Profile Wn) (Pm : Profile Wm) (Rn : Radau l Wn ηn) (Rm : Radau l Wm ηm)
    (hW : ∀ x ∈ Ioo (0 : ℝ) 1, Wn x < Wm x) : apsidal l ηn < apsidal l ηm := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  set d : ℝ → ℝ := fun x => ηn x - ηm x with hd
  set A : ℝ → ℝ := fun x => ηn x + ηm x - 1 + 2 * Wn x with hA
  set S : ℝ → ℝ := fun x => 2 * (Wm x - Wn x) * (ηm x + 1) with hS
  have dd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt d ((-(A x) * d x + S x) / x) x := fun x hx =>
    ((Rn.ode x hx).fun_sub (Rm.ode x hx)).congr_deriv (by simp only [hd, hA, hS]; ring)
  have Ac : ContinuousOn A (Ioo 0 1) :=
    ((Rn.cont.add Rm.cont).sub continuousOn_const).add (continuousOn_const.mul Pn.cont)
  have Spos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < S x := fun x hx =>
    mul_pos (mul_pos two_pos (sub_pos.2 (hW x hx))) (by linarith [Rm.lower Pm hl x hx])
  have Al : Tendsto A (𝓝[>] 0) (𝓝 (2 * l + 1)) := by
    have := ((Rn.centre.add Rm.centre).sub_const 1).add (Pn.centre.const_mul 2)
    rwa [show (l : ℝ) - 2 + (l - 2) - 1 + 2 * 3 = 2 * l + 1 by ring] at this
  have dl : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have := Rn.centre.sub Rm.centre
    rwa [sub_self] at this
  have nn := nonneg_of_linear dd Ac (fun x hx => (Spos x hx).le) Al (by positivity) dl
  have pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x := by
    intro x hx
    refine lt_of_le_of_ne (nn x hx) (fun h => ?_)
    have hmin : IsLocalMin d x := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [← h]
      exact nn y hy
    have := hmin.hasDerivAt_eq_zero (dd x hx)
    rw [← h, mul_zero, zero_add, div_eq_zero_iff] at this
    rcases this with h' | h'
    · exact (Spos x hx).ne' h'
    · exact hx.1.ne' h'
  -- at the surface
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set K : ℝ := 2 * (l + 1) + 6 with hK
  have vd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => d y * y ^ K)
      (y ^ (K - 1) * (K * d y + y * ((-(A y) * d y + S y) / y))) y := fun y hy =>
    weighted_deriv hy.1 (dd y hy)
  have sub : Ico (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := fun y hy =>
    ⟨lt_of_lt_of_le (by norm_num) hy.1, hy.2⟩
  have mono : MonotoneOn (fun y => d y * y ^ K) (Ico (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun y hy => (vd y (sub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (vd y (sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_)
    have hyI := sub (interior_subset hy)
    rw [(vd y hyI).deriv]
    refine mul_nonneg (Real.rpow_nonneg hyI.1.le _) ?_
    rw [mul_div_cancel₀ _ hyI.1.ne']
    have h1 : A y ≤ K := by
      have a := Rn.upper Pn y hyI
      have b := Rm.upper Pm y hyI
      have c := Pn.le y hyI
      simp only [hA, hK]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (pos y hyI).le, (Spos y hyI).le]
  have dlim : Tendsto d (𝓝[<] 1) (𝓝 (surf ηn - surf ηm)) :=
    (Rn.tendsto_surf Pn hl).sub (Rm.tendsto_surf Pm hl)
  have vlim : Tendsto (fun y => d y * y ^ K) (𝓝[<] 1) (𝓝 (surf ηn - surf ηm)) := by
    have p : Tendsto (fun y : ℝ => y ^ K) (𝓝[<] 1) (𝓝 1) := by
      have h : ContinuousAt (fun y : ℝ => y ^ K) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have h' := h.tendsto
      rw [Real.one_rpow] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have := dlim.mul p
    rwa [mul_one] at this
  have surfpos : 0 < surf ηn - surf ηm := by
    have h0 : 0 < d (1 / 2) * (1 / 2) ^ K :=
      mul_pos (pos _ half) (Real.rpow_pos_of_pos (by norm_num) _)
    refine lt_of_lt_of_le h0 (ge_of_tendsto vlim ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy
    exact mono ⟨le_rfl, by norm_num⟩ ⟨hy.1.le, hy.2⟩ hy.1.le
  have bn := (Rn.surf_mem Pn hl).1
  have bm := (Rm.surf_mem Pm hl).1
  unfold apsidal
  have pn : 0 < 2 * ((l : ℝ) + surf ηn) := by linarith
  have pm : 0 < 2 * ((l : ℝ) + surf ηm) := by linarith
  rw [div_lt_div_iff₀ pn pm]
  have l0 : (0 : ℝ) < 2 * l + 1 := by positivity
  nlinarith [mul_pos l0 surfpos]

end Row7
