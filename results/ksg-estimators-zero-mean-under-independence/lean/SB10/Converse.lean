import SB10.Limit

/-!
# CONVERSE.md, Theorem 2 and its corollary

Steps 2 to 4: a Besicovitch maximal bound, the limit `α → 0`, and the second estimator.
-/

namespace SB10

open Finset Equiv MeasureTheory Metric Filter Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-! ## Step 2: the maximal bound -/

/-- **Maximal inequality.** The set of centres of balls on which `τ` exceeds `t` times `ρ` has
`ρ`-mass at most `C / t`, with `C` depending only on the space and `τ` a probability law. -/
lemma maximal_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ C : ℕ, ∀ (ρ τ : Measure G) [IsProbabilityMeasure τ] (t : ℝ≥0∞), t ≠ 0 → t ≠ ⊤ →
      ρ {z | ∃ r : ℝ, 0 < r ∧ t * ρ (closedBall z r) ≤ τ (closedBall z r)} ≤ C / t := by
  obtain ⟨N, θ, hθ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := G)
  refine ⟨N, fun ρ τ _ t ht0 htt => ?_⟩
  set A : ℕ → Set G := fun R =>
    {z | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ t * ρ (closedBall z r) ≤ τ (closedBall z r)} with hA
  have hU : {z | ∃ r : ℝ, 0 < r ∧ t * ρ (closedBall z r) ≤ τ (closedBall z r)} = ⋃ R, A R := by
    ext z
    simp only [hA, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r, h0, h⟩
      obtain ⟨R, hR⟩ := exists_nat_ge r
      exact ⟨R, r, h0, hR, h⟩
    · rintro ⟨_, r, h0, _, h⟩
      exact ⟨r, h0, h⟩
  have hmono : Monotone A := by
    intro R S h z ⟨r, h0, hR, hz⟩
    exact ⟨r, h0, hR.trans (by exact_mod_cast h), hz⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun R => ?_
  have hex : ∀ z : A R, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      t * ρ (closedBall (z : G) r) ≤ τ (closedBall (z : G) r) := fun z => z.2
  choose r h0 hR hz using hex
  let q : Besicovitch.BallPackage (A R) G :=
    { c := fun z => z
      r := r
      rpos := h0
      r_bound := R
      r_le := hR }
  obtain ⟨s, hs, hcov⟩ := Besicovitch.exist_disjoint_covering_families hθ hN q
  have hcount : ∀ i, (s i).Countable := fun i =>
    (hs i).countable_of_nonempty_interior fun z _ =>
      (nonempty_ball.2 (q.rpos z)).mono ball_subset_interior_closedBall
  have hsub : A R ⊆ ⋃ i, ⋃ z ∈ s i, closedBall (q.c z) (q.r z) := by
    intro z hzA
    have : z ∈ Set.range q.c := ⟨⟨z, hzA⟩, rfl⟩
    refine Set.iUnion_mono (fun i => Set.iUnion₂_mono fun _ _ => ball_subset_closedBall) (hcov this)
  have one : ∀ i, ρ (⋃ z ∈ s i, closedBall (q.c z) (q.r z)) ≤ t⁻¹ := by
    intro i
    calc ρ (⋃ z ∈ s i, closedBall (q.c z) (q.r z))
        ≤ ∑' z : s i, ρ (closedBall (q.c z) (q.r z)) := measure_biUnion_le _ (hcount i) _
      _ ≤ ∑' z : s i, t⁻¹ * τ (closedBall (q.c z) (q.r z)) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htt),
            mul_comm]
          exact hz z.1
      _ = t⁻¹ * τ (⋃ z ∈ s i, closedBall (q.c z) (q.r z)) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion (hcount i) (hs i)
            fun _ _ => isClosed_closedBall.measurableSet]
      _ ≤ t⁻¹ * 1 := by gcongr; exact prob_le_one
      _ = t⁻¹ := mul_one _
  calc ρ (A R) ≤ ρ (⋃ i, ⋃ z ∈ s i, closedBall (q.c z) (q.r z)) := measure_mono hsub
    _ ≤ ∑ i, ρ (⋃ z ∈ s i, closedBall (q.c z) (q.r z)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, t⁻¹ := sum_le_sum fun i _ => one i
    _ = N / t := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-! ## The ratio of ball masses -/

/-- `ν(B)/μ(B)` in the notation of CONVERSE.md: product law over joint law. -/
noncomputable def ratio (ρ : Measure (E × F)) (z : E × F) (r : ℝ) : ℝ≥0∞ :=
  (ρ.fst.prod ρ.snd) (closedBall z r) / ρ (closedBall z r)

/-- The supremum of the ratio over positive rational radii. -/
noncomputable def sup_ratio (ρ : Measure (E × F)) (z : E × F) : ℝ≥0∞ :=
  ⨆ r : {q : ℚ // 0 < q}, ratio ρ z (r : ℚ)

/-- `G(z) = log⁺ sup ratio`. -/
noncomputable def Gz (ρ : Measure (E × F)) (z : E × F) : ℝ :=
  Real.log (max 1 (sup_ratio ρ z).toReal)

lemma measurable_mass (ρ τ : Measure (E × F)) [SFinite τ] (r : ℝ) :
    Measurable fun z => τ (closedBall z r) := by
  have hs : MeasurableSet {p : (E × F) × (E × F) | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left (ν := τ) hs

lemma measurable_sup_ratio (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] :
    Measurable (sup_ratio ρ) :=
  Measurable.iSup fun _ => (measurable_mass ρ _ _).div (measurable_mass ρ ρ _)

lemma measurable_Gz (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] : Measurable (Gz ρ) :=
  Real.measurable_log.comp (measurable_const.max (measurable_sup_ratio ρ).ennreal_toReal)

lemma Gz_nonneg (ρ : Measure (E × F)) (z : E × F) : 0 ≤ Gz ρ z :=
  Real.log_nonneg (le_max_left _ _)

lemma sup_ratio_bound (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] :
    ∃ C : ℕ, ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ → ρ {z | t < sup_ratio ρ z} ≤ C / t := by
  obtain ⟨C, hC⟩ := maximal_bound (G := E × F)
  refine ⟨C, fun t ht0 htt => le_trans (measure_mono fun z hz => ?_)
    (hC ρ (ρ.fst.prod ρ.snd) t ht0 htt)⟩
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 (show t < sup_ratio ρ z from hz)
  refine ⟨(r : ℚ), by exact_mod_cast r.2, ?_⟩
  exact ENNReal.mul_le_of_le_div hr.le

lemma ae_sup_ratio_lt_top (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] :
    ∀ᵐ z ∂ρ, sup_ratio ρ z < ⊤ := by
  obtain ⟨C, hC⟩ := sup_ratio_bound ρ
  have h : ρ {z | sup_ratio ρ z = ⊤} = 0 := by
    by_contra h
    have lim : Tendsto (fun m : ℕ => (C : ℝ≥0∞) / m) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_div (a := (C : ℝ≥0∞)) ENNReal.tendsto_nat_nhds_top
        (Or.inr (ENNReal.natCast_ne_top C))
      rwa [ENNReal.div_top] at this
    obtain ⟨m, hm, hm0⟩ := ((lim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h))).and
      (eventually_gt_atTop 0)).exists
    have : ρ {z | sup_ratio ρ z = ⊤} ≤ C / m := by
      refine le_trans (measure_mono fun z hz => ?_)
        (hC m (by exact_mod_cast hm0.ne') (ENNReal.natCast_ne_top m))
      have hz' : sup_ratio ρ z = ⊤ := hz
      change (m : ℝ≥0∞) < sup_ratio ρ z
      rw [hz']
      exact ENNReal.natCast_lt_top m
    exact absurd (lt_of_le_of_lt this hm) (lt_irrefl _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz
  exact lt_top_iff_ne_top.2 hz

lemma integrable_Gz (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] : Integrable (Gz ρ) ρ := by
  obtain ⟨C, hC⟩ := sup_ratio_bound ρ
  refine ⟨(measurable_Gz ρ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (Gz_nonneg ρ)),
    lintegral_eq_lintegral_meas_lt ρ (Eventually.of_forall (Gz_nonneg ρ))
      (measurable_Gz ρ).aemeasurable]
  have h : ∀ s ∈ Set.Ioi (0 : ℝ), ρ {z | s < Gz ρ z} ≤ C * ENNReal.ofReal (Real.exp (-s)) := by
    intro s hs
    rw [Set.mem_Ioi] at hs
    have e0 : ENNReal.ofReal (Real.exp s) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    refine le_trans (measure_mono fun z hz => ?_) (le_trans (hC _ e0 ENNReal.ofReal_ne_top) ?_)
    · have hz' : s < Real.log (max 1 (sup_ratio ρ z).toReal) := hz
      rw [Real.lt_log_iff_exp_lt (lt_of_lt_of_le one_pos (le_max_left _ _)), lt_max_iff] at hz'
      rcases hz' with h | h
      · exact absurd h (not_lt.2 (Real.one_le_exp hs.le))
      · exact (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (by
          intro htop; rw [htop, ENNReal.toReal_top] at h
          exact absurd h (not_lt.2 (Real.exp_pos _).le))).2 h
    · rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi h) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top C)]
  refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top C) ?_
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun s => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-! ## Step 3: `α → 0` -/

/-- What `φ_α` is in terms of the ratio at the radius `r_α`. -/
lemma phi_eq (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (hz : Good ρ z) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    0 < (ratio ρ z (rad ρ α z)).toReal ∧
      phi ρ α z = -Real.log (ratio ρ z (rad ρ α z)).toReal := by
  obtain ⟨hF, hr0, _⟩ := rad_spec ρ hz h0 h1
  set r := rad ρ α z with hr
  have pos : α ≤ ρ.fst.real (closedBall z.1 r) ∧ α ≤ ρ.snd.real (closedBall z.2 r) := by
    rw [← hF]
    constructor
    · change ρ.real (closedBall z r) ≤ ρ.fst.real (closedBall z.1 r)
      rw [measureReal_def, measureReal_def, Measure.fst_apply isClosed_closedBall.measurableSet]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw => ?_)
      rw [← closedBall_prod_same] at hw
      exact hw.1
    · change ρ.real (closedBall z r) ≤ ρ.snd.real (closedBall z.2 r)
      rw [measureReal_def, measureReal_def, Measure.snd_apply isClosed_closedBall.measurableSet]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw => ?_)
      rw [← closedBall_prod_same] at hw
      exact hw.2
  have mx0 := lt_of_lt_of_le h0 pos.1
  have my0 := lt_of_lt_of_le h0 pos.2
  have e : (ratio ρ z r).toReal
      = ρ.fst.real (closedBall z.1 r) * ρ.snd.real (closedBall z.2 r) / α := by
    have hρ : (ρ (closedBall z r)).toReal = α := hF
    unfold ratio
    rw [ENNReal.toReal_div, hρ, ← closedBall_prod_same, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [e]
  refine ⟨div_pos (mul_pos mx0 my0) h0, ?_⟩
  rw [Real.log_div (mul_pos mx0 my0).ne' h0.ne', Real.log_mul mx0.ne' my0.ne', phi, ← hr]
  ring

/-- `φ_α ≥ -G`. -/
lemma neg_Gz_le_phi (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (hz : Good ρ z)
    (hsup : sup_ratio ρ z < ⊤) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : -Gz ρ z ≤ phi ρ α z := by
  obtain ⟨hF, hr0, _⟩ := rad_spec ρ hz h0 h1
  obtain ⟨hpos, hphi⟩ := phi_eq ρ hz h0 h1
  set r := rad ρ α z with hr
  rw [hphi, neg_le_neg_iff]
  refine Real.log_le_log hpos (le_trans ?_ (le_max_right _ _))
  -- continuity of the ratio at `r`
  have cont : Tendsto (fun s => ρ.fst.real (closedBall z.1 s) * ρ.snd.real (closedBall z.2 s)
      / Fz ρ z s) (𝓝 r) (𝓝 (ρ.fst.real (closedBall z.1 r) * ρ.snd.real (closedBall z.2 r)
      / Fz ρ z r)) :=
    (((continuous_ball ρ.fst z.1 hz.sx).tendsto r).mul
      ((continuous_ball ρ.snd z.2 hz.sy).tendsto r)).div ((continuous_Fz ρ hz).tendsto r)
      (by rw [hF]; exact h0.ne')
  have e : ∀ s, (ratio ρ z s).toReal
      = ρ.fst.real (closedBall z.1 s) * ρ.snd.real (closedBall z.2 s) / Fz ρ z s := by
    intro s
    unfold ratio
    rw [ENNReal.toReal_div, ← closedBall_prod_same, Measure.prod_prod, ENNReal.toReal_mul,
      closedBall_prod_same]
    rfl
  simp only [← e] at cont
  have hq : ∃ u : ℕ → ℚ, (∀ n, r < u n) ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 r) := by
    have : ∀ n : ℕ, ∃ q : ℚ, r < q ∧ (q : ℝ) < r + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (lt_add_of_pos_right r (by positivity))
    choose u h1 h2 using this
    refine ⟨u, h1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (h1 n).le) fun n => (h2 n).le⟩
    have := (tendsto_const_nhds (x := r)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  obtain ⟨u, hu, hlim⟩ := hq
  refine le_of_tendsto (cont.comp hlim) (Eventually.of_forall fun n => ?_)
  have hu0 : (0 : ℚ) < u n := by exact_mod_cast hr0.trans (hu n)
  exact ENNReal.toReal_mono hsup.ne (le_iSup (fun q : {q : ℚ // 0 < q} => ratio ρ z (q : ℚ))
    ⟨u n, hu0⟩)

/-- The radius tends to `0` through positive values as `α` does. -/
lemma tendsto_rad (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (hz : Good ρ z)
    {α : ℕ → ℝ} (h0 : ∀ m, 0 < α m) (h1 : ∀ m, α m < 1) (hα : Tendsto α atTop (𝓝 0)) :
    Tendsto (fun m => rad ρ (α m) z) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩,
    Eventually.of_forall fun m => (rad_spec ρ hz (h0 m) (h1 m)).2.1⟩
  · exact Eventually.of_forall fun m => ha.trans (rad_spec ρ hz (h0 m) (h1 m)).2.1
  · have hpos : 0 < Fz ρ z (a / 2) :=
      ENNReal.toReal_pos (hz.pos _ (half_pos ha)).ne' (measure_ne_top _ _)
    filter_upwards [hα.eventually (gt_mem_nhds hpos)] with m hm
    obtain ⟨hF, _, _⟩ := rad_spec ρ hz (h0 m) (h1 m)
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (half_lt_self ha)
    have := Fz_mono ρ z h.le
    rw [hF] at this
    exact absurd hm (not_lt.2 this)

/-- **Step 3.** If `X` and `Y` are dependent, `E φ_α > 0` for all small regular `α`. -/
theorem exists_pos_integral_phi (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (hμ : NullSpheres ρ.fst) (hν : NullSpheres ρ.snd) (hdep : ρ ≠ ρ.fst.prod ρ.snd) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ α, 0 < α → α < α₀ → (∀ᵐ z ∂ρ, Regular ρ α z) →
      0 < ∫ z, phi ρ α z ∂ρ := by
  by_contra hcon
  push Not at hcon
  have : ∀ m : ℕ, ∃ α, 0 < α ∧ α < 1 / ((m : ℝ) + 2) ∧ (∀ᵐ z ∂ρ, Regular ρ α z) ∧
      ∫ z, phi ρ α z ∂ρ ≤ 0 := by
    intro m
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    exact hcon _ (by positivity) ((div_le_one h2).2 (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith))
  choose α h0 hlt hreg hneg using this
  have h1 : ∀ m, α m < 1 := by
    intro m
    refine (hlt m).trans_le ((div_le_one (by positivity)).2 ?_)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hα : Tendsto α atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun m => (h0 m).le)
      fun m => (hlt m).le.trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hint : ∀ m, Integrable (phi ρ (α m)) ρ := fun m =>
    (tendsto_I1 ρ hμ hν (h0 m) (h1 m) (hreg m)).1
  set h : E × F → ℝ≥0∞ := (ρ.fst.prod ρ.snd).rnDeriv ρ with hh
  have hhm : Measurable h := Measure.measurable_rnDeriv _ _
  set t : E × F → ℝ := fun z =>
    if (h z).toReal = 0 then 2 else min (-Real.log (h z).toReal) 2 with ht
  have htm : Measurable t :=
    Measurable.ite (hhm.ennreal_toReal (measurableSet_singleton 0)) measurable_const
      ((Real.measurable_log.comp hhm.ennreal_toReal).neg.min measurable_const)
  have tge : ∀ z, 1 - (h z).toReal ≤ t z ∧ ((h z).toReal ≠ 1 → 1 - (h z).toReal < t z) := by
    intro z
    have hn : 0 ≤ (h z).toReal := ENNReal.toReal_nonneg
    simp only [ht]
    split_ifs with h0'
    · rw [h0']; norm_num
    have hp : 0 < (h z).toReal := lt_of_le_of_ne hn (Ne.symm h0')
    constructor
    · exact le_min (by linarith [Real.log_le_sub_one_of_pos hp]) (by linarith)
    · intro h1'
      exact lt_min (by linarith [Real.log_lt_sub_one_of_pos hp h1']) (by linarith)
  have hle : ∀ᵐ z ∂ρ, ENNReal.ofReal (Gz ρ z + t z)
      ≤ liminf (fun m => ENNReal.ofReal (phi ρ (α m) z + Gz ρ z)) atTop ∧ 0 ≤ Gz ρ z + t z := by
    filter_upwards [ae_good ρ hμ hν, ae_sup_ratio_lt_top ρ,
      Besicovitch.ae_tendsto_rnDeriv (ρ.fst.prod ρ.snd) ρ,
      Measure.rnDeriv_lt_top (ρ.fst.prod ρ.snd) ρ] with z hz hsup hlim hfin
    have hr := tendsto_rad ρ hz h0 h1 hα
    have hq : Tendsto (fun m => (ratio ρ z (rad ρ (α m) z)).toReal) atTop (𝓝 (h z).toReal) :=
      (ENNReal.tendsto_toReal hfin.ne).comp (hlim.comp hr)
    have low : ∀ m, 0 ≤ phi ρ (α m) z + Gz ρ z := fun m => by
      linarith [neg_Gz_le_phi ρ hz hsup (h0 m) (h1 m)]
    simp only [ht]
    split_ifs with hz0
    · have top : Tendsto (fun m => phi ρ (α m) z + Gz ρ z) atTop atTop := by
        refine tendsto_atTop_add_const_right _ _ ?_
        rw [hz0] at hq
        have hq' : Tendsto (fun m => (ratio ρ z (rad ρ (α m) z)).toReal) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun m => (phi_eq ρ hz (h0 m) (h1 m)).1⟩
        exact (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hq')).congr
          fun m => ((phi_eq ρ hz (h0 m) (h1 m)).2).symm
      have : Tendsto (fun m => ENNReal.ofReal (phi ρ (α m) z + Gz ρ z)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp top
      rw [this.liminf_eq]
      exact ⟨le_top, by linarith [Gz_nonneg ρ z]⟩
    · have hp : Tendsto (fun m => phi ρ (α m) z + Gz ρ z) atTop
          (𝓝 (-Real.log (h z).toReal + Gz ρ z)) :=
        (((hq.log hz0).neg).congr fun m => ((phi_eq ρ hz (h0 m) (h1 m)).2).symm).add_const _
      have hnn : 0 ≤ -Real.log (h z).toReal + Gz ρ z :=
        ge_of_tendsto hp (Eventually.of_forall low)
      have hl : liminf (fun m => ENNReal.ofReal (phi ρ (α m) z + Gz ρ z)) atTop
          = ENNReal.ofReal (-Real.log (h z).toReal + Gz ρ z) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp hp).liminf_eq
      rw [hl]
      refine ⟨ENNReal.ofReal_le_ofReal ?_, ?_⟩
      · rw [add_comm (-Real.log _)]
        gcongr
        exact min_le_left _ _
      · have := Gz_nonneg ρ z
        rcases le_total (-Real.log (h z).toReal) 2 with c | c
        · rw [min_eq_left c]; linarith
        · rw [min_eq_right c]; linarith
  -- integrability
  have hGi := integrable_Gz ρ
  have hhi : Integrable (fun z => (h z).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hh1 : ∫ z, (h z).toReal ∂ρ ≤ 1 := by
    rw [hh, ← probReal_univ (μ := ρ.fst.prod ρ.snd)]
    exact le_trans (le_of_eq (setIntegral_univ (μ := ρ)).symm) (by
      rw [measureReal_def, setIntegral_univ,
        integral_toReal hhm.aemeasurable (Measure.rnDeriv_lt_top _ _)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) Measure.lintegral_rnDeriv_le)
  have hti : Integrable t ρ := by
    refine Integrable.mono' ((hhi.add (integrable_const 2))) htm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have hn : 0 ≤ (h z).toReal := ENNReal.toReal_nonneg
    have h2 : t z ≤ 2 := by
      simp only [ht]; split_ifs
      exacts [le_rfl, min_le_right _ _]
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor <;> linarith [(tge z).1]
  -- Fatou
  have fatou : ∫⁻ z, ENNReal.ofReal (Gz ρ z + t z) ∂ρ ≤ ENNReal.ofReal (∫ z, Gz ρ z ∂ρ) := by
    have hm : ∀ m, AEMeasurable (fun z => ENNReal.ofReal (phi ρ (α m) z + Gz ρ z)) ρ := fun m =>
      ((hint m).add hGi).aemeasurable.ennreal_ofReal
    calc ∫⁻ z, ENNReal.ofReal (Gz ρ z + t z) ∂ρ
        ≤ ∫⁻ z, liminf (fun m => ENNReal.ofReal (phi ρ (α m) z + Gz ρ z)) atTop ∂ρ :=
          lintegral_mono_ae (hle.mono fun z hz => hz.1)
      _ ≤ liminf (fun m => ∫⁻ z, ENNReal.ofReal (phi ρ (α m) z + Gz ρ z) ∂ρ) atTop :=
          lintegral_liminf_le' hm
      _ ≤ ENNReal.ofReal (∫ z, Gz ρ z ∂ρ) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
          have nn : ∀ᵐ z ∂ρ, 0 ≤ phi ρ (α m) z + Gz ρ z := by
            filter_upwards [ae_good ρ hμ hν, ae_sup_ratio_lt_top ρ] with z hz hsup
            linarith [neg_Gz_le_phi ρ hz hsup (h0 m) (h1 m)]
          have i2 : Integrable (fun z => phi ρ (α m) z + Gz ρ z) ρ := (hint m).add hGi
          rw [← ofReal_integral_eq_lintegral_ofReal i2 nn, integral_add (hint m) hGi]
          exact ENNReal.ofReal_le_ofReal (by linarith [hneg m])
  have htle : ∫ z, t z ∂ρ ≤ 0 := by
    have i2 : Integrable (fun z => Gz ρ z + t z) ρ := hGi.add hti
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (hle.mono fun z hz => hz.2),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg (Gz_nonneg ρ)), integral_add hGi hti] at fatou
    linarith
  -- hence `h = 1`
  have d0 : ∀ z, 0 ≤ t z - (1 - (h z).toReal) := fun z => by linarith [(tge z).1]
  have i1 : Integrable (fun z => 1 - (h z).toReal) ρ := (integrable_const 1).sub hhi
  have di : Integrable (fun z => t z - (1 - (h z).toReal)) ρ := hti.sub i1
  have dz : ∫ z, (t z - (1 - (h z).toReal)) ∂ρ = 0 := by
    refine le_antisymm ?_ (integral_nonneg d0)
    rw [integral_sub hti i1, integral_sub (integrable_const 1) hhi, integral_const, probReal_univ,
      one_smul]
    linarith
  have hone : h =ᵐ[ρ] 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg d0 di).1 dz] with z hz
    have hz' : t z - (1 - (h z).toReal) = 0 := hz
    have : (h z).toReal = 1 := by
      by_contra c
      linarith [(tge z).2 c]
    exact (ENNReal.toReal_eq_one_iff _).1 this
  have hle' : ρ ≤ ρ.fst.prod ρ.snd := by
    have := Measure.withDensity_rnDeriv_le (ρ.fst.prod ρ.snd) ρ
    rwa [← hh, withDensity_congr_ae hone, withDensity_one] at this
  exact hdep (Measure.eq_of_le_of_measure_univ_eq hle' (by rw [measure_univ, measure_univ]))

/-! ## Step 4: the second estimator -/

/-- Sample by sample, `(9) ≥ (8) - 1/k` when there are no X- or Y-distance ties. -/
lemma ksg2_ge {G H' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H'] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (x : Fin (n + 1) → G) (y : Fin (n + 1) → H')
    (h : ∀ i, Function.Injective (dist' x i) ∧ Function.Injective (dist' y i)) :
    ksg1 k x y - 1 / (k : ℝ) ≤ ksg2 k x y := by
  have one : ∀ a b : Fin n → ℝ, Function.Injective a → mX k a b ≤ nX k a b + 1 := by
    intro a b ha
    obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint a b)
    have hne : (nbrs k a b).Nonempty := ⟨p, by simp [nbrs, hp]⟩
    set e := kth k (joint a b) with he
    have hm : maxOn (nbrs k a b) a ≤ e := by
      rw [maxOn, dite_eq_left hne]
      refine sup'_le _ _ fun j hj => ?_
      exact le_trans (le_max_left _ _) (mem_filter.1 hj).2
    have s1 : mX k a b ≤ #{j | a j ≤ e} := by
      refine card_le_card fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.trans hm
    have s2 : #{j | a j ≤ e} ≤ #{j | a j < e} + #{j | a j = e} := by
      refine le_trans (card_le_card fun j hj => ?_) (card_union_le _ _)
      simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.lt_or_eq
    have s3 : #{j | a j = e} ≤ 1 := card_le_one.2 fun i hi j hj =>
      ha ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    exact le_trans s1 (le_trans s2 (Nat.add_le_add_left s3 _))
  have per : ∀ i, psi (mX k (dist' x i) (dist' y i)) + psi (mY k (dist' x i) (dist' y i))
      ≤ psi (nX k (dist' x i) (dist' y i) + 1) + psi (nY k (dist' x i) (dist' y i) + 1) := by
    intro i
    refine add_le_add (psi_mono (mX_pos hk hkn _ _) (one _ _ (h i).1))
      (psi_mono (mY_pos hk hkn _ _) ?_)
    rw [← mX_swap, ← nX_swap]
    exact one _ _ (h i).2
  have := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => per i)
    (inv_nonneg.2 (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity))
  unfold ksg1 ksg2
  linarith

/-- The means `I1`, `I2` are genuine: both estimators are integrable under every joint law. -/
theorem integrable_ksg_law (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Integrable (fun s => ksg1 k (fun i => (s i).1) fun i => (s i).2)
        (Measure.pi fun _ : Fin (n + 1) => ρ) ∧
      Integrable (fun s => ksg2 k (fun i => (s i).1) fun i => (s i).2)
        (Measure.pi fun _ : Fin (n + 1) => ρ) := by
  set P := Measure.pi fun _ : Fin (n + 1) => ρ with hP
  have mp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin (n + 1))) P
      (P.map (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin (n + 1)))) :=
    ⟨(MeasurableEquiv.arrowProdEquivProdArrow E F (Fin (n + 1))).measurable, rfl⟩
  exact ⟨mp.integrable_comp_of_integrable (integrable_ksg1 (E := E) (F := F) hk hkn _),
    mp.integrable_comp_of_integrable (integrable_ksg2 (E := E) (F := F) hk hkn _)⟩

lemma I2_ge (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (hμ : NullSpheres ρ.fst)
    (hν : NullSpheres ρ.snd) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    I1 ρ n k - 1 / (k : ℝ) ≤ I2 ρ n k := by
  set P := Measure.pi fun _ : Fin (n + 1) => ρ with hP
  obtain ⟨i1, i2⟩ := integrable_ksg_law ρ (n := n) hk hkn
  have : I1 ρ n k - 1 / (k : ℝ)
      = ∫ s, (ksg1 k (fun i => (s i).1) (fun i => (s i).2) - 1 / (k : ℝ)) ∂P := by
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [this]
  refine integral_mono_ae (i1.sub (integrable_const _)) i2 ?_
  filter_upwards [ae_distinct (n := n) ρ hμ hν] with s hs
  exact ksg2_ge hk hkn _ _ fun i => ⟨(hs i).1, (hs i).2.1⟩

/-! ## Theorem 2 and its corollary -/

/-- **Theorem 2.** If `X` and `Y` are dependent (`ρ` is not the product of its marginals) and both
marginals have null spheres, there is `α₀ > 0` such that for almost every `α ∈ (0, α₀)`,
`I1(N, k) > 0` and `I2(N, k) > 0` for all large `N`, with `k = ⌊αN⌋`, `N = n + 1`. -/
theorem theorem2 (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (hμ : NullSpheres ρ.fst)
    (hν : NullSpheres ρ.snd) (hdep : ρ ≠ ρ.fst.prod ρ.snd) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ᵐ α ∂(volume : Measure ℝ), α ∈ Set.Ioo 0 α₀ →
      ∀ᶠ n in atTop, 1 ≤ kfrac α n ∧ kfrac α n ≤ n ∧
        0 < I1 ρ n (kfrac α n) ∧ 0 < I2 ρ n (kfrac α n) := by
  obtain ⟨α₀, h0, h1, h⟩ := exists_pos_integral_phi ρ hμ hν hdep
  refine ⟨α₀, h0, h1, ?_⟩
  filter_upwards [ae_regular ρ] with α hreg hα
  have ha0 : 0 < α := hα.1
  have ha1 : α < 1 := lt_of_lt_of_le hα.2 h1
  have pos := h α ha0 hα.2 hreg
  have lim := (tendsto_I1 ρ hμ hν ha0 ha1 hreg).2
  have small : Tendsto (fun n => 1 / (kfrac α n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_kfrac_atTop ha0)
  have lim2 := lim.sub small
  rw [sub_zero] at lim2
  filter_upwards [eventually_kfrac ha0 ha1, lim.eventually (eventually_gt_nhds pos),
    lim2.eventually (eventually_gt_nhds pos)] with n hn p1 p2
  exact ⟨hn.1, hn.2.1, p1, lt_of_lt_of_le p2 (I2_ge ρ hμ hν hn.1 hn.2.1)⟩

lemma exists_pos_of_dependent (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (hμ : NullSpheres ρ.fst) (hν : NullSpheres ρ.snd) (hdep : ρ ≠ ρ.fst.prod ρ.snd) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 0 < I1 ρ n k ∧ 0 < I2 ρ n k := by
  obtain ⟨α₀, h0, _, h⟩ := theorem2 ρ hμ hν hdep
  have : ∃ α ∈ Set.Ioo 0 α₀, ∀ᶠ n in atTop, 1 ≤ kfrac α n ∧ kfrac α n ≤ n ∧
      0 < I1 ρ n (kfrac α n) ∧ 0 < I2 ρ n (kfrac α n) := by
    by_contra c
    have : volume (Set.Ioo 0 α₀) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h] with α ha hmem
      exact c ⟨α, hmem, ha hmem⟩
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨α, _, hα⟩ := this
  obtain ⟨n, hn⟩ := hα.exists
  exact ⟨n, _, hn⟩

/-- **Corollary of Theorem 2, first estimator:** mean zero at every `(N, k)` with `N ≥ 2`,
`1 ≤ k ≤ N - 1` implies that `X` and `Y` are independent. -/
theorem corollary_converse_first (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (hμ : NullSpheres ρ.fst) (hν : NullSpheres ρ.snd)
    (h : ∀ n k : ℕ, 1 ≤ k → k ≤ n → I1 ρ n k = 0) : ρ = ρ.fst.prod ρ.snd := by
  by_contra hdep
  obtain ⟨n, k, hk, hkn, p, _⟩ := exists_pos_of_dependent ρ hμ hν hdep
  exact p.ne' (h n k hk hkn)

/-- **Corollary of Theorem 2, second estimator.** -/
theorem corollary_converse_second (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (hμ : NullSpheres ρ.fst) (hν : NullSpheres ρ.snd)
    (h : ∀ n k : ℕ, 1 ≤ k → k ≤ n → I2 ρ n k = 0) : ρ = ρ.fst.prod ρ.snd := by
  by_contra hdep
  obtain ⟨n, k, hk, hkn, _, p⟩ := exists_pos_of_dependent ρ hμ hν hdep
  exact p.ne' (h n k hk hkn)

/-- The hypotheses of Theorem 2 are satisfiable by a dependent law. -/
example : ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 0 < I1 twoSquares n k ∧ 0 < I2 twoSquares n k :=
  exists_pos_of_dependent twoSquares
    (by rw [Measure.fst, twoSquares_fst]; exact nullSpheres_halfHalf)
    (by rw [Measure.snd, twoSquares_snd]; exact nullSpheres_halfHalf)
    twoSquares_dependent

end SB10
