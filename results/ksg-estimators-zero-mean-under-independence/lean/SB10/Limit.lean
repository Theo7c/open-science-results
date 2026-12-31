import SB10.LastK

/-!
# CONVERSE.md, Theorem 2, Step 1: the limit of the first estimator at a fixed fraction `k/N`

`ρ` is the joint law of `(X, Y)`; `ρ.fst`, `ρ.snd` are the laws of `X` and `Y`. The norm on `E × F`
is Mathlib's maximum norm, so `closedBall z r` is the product of the two closed balls.
-/

namespace SB10

open Finset Equiv MeasureTheory Metric Filter Topology ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The mean of the first estimator, `I1(N, k)` with `N = n + 1`. -/
noncomputable def I1 (ρ : Measure (E × F)) (n k : ℕ) : ℝ :=
  ∫ s, ksg1 k (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ)

/-- The mean of the second estimator, `I2(N, k)` with `N = n + 1`. -/
noncomputable def I2 (ρ : Measure (E × F)) (n k : ℕ) : ℝ :=
  ∫ s, ksg2 k (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ)

/-- X-distances from the point `z` to the points `w`. -/
noncomputable def dX {n : ℕ} (z : E × F) (w : Fin n → E × F) : Fin n → ℝ := fun j => ‖(w j).1 - z.1‖

/-- Y-distances from the point `z` to the points `w`. -/
noncomputable def dY {n : ℕ} (z : E × F) (w : Fin n → E × F) : Fin n → ℝ := fun j => ‖(w j).2 - z.2‖

/-- The part of the first estimator that belongs to the centre `z`. -/
noncomputable def V (n k : ℕ) (z : E × F) (w : Fin n → E × F) : ℝ :=
  psi k + psi (n + 1) - (psi (nX k (dX z w) (dY z w) + 1) + psi (nY k (dX z w) (dY z w) + 1))

/-- The joint ball mass `F_z(r)`. -/
noncomputable def Fz (ρ : Measure (E × F)) (z : E × F) (r : ℝ) : ℝ := ρ.real (closedBall z r)

/-- The smallest radius with joint ball mass at least `α`. -/
noncomputable def rad (ρ : Measure (E × F)) (α : ℝ) (z : E × F) : ℝ := sInf {r | α ≤ Fz ρ z r}

/-- The limit `φ_α(z)`. -/
noncomputable def phi (ρ : Measure (E × F)) (α : ℝ) (z : E × F) : ℝ :=
  Real.log α - Real.log (ρ.fst.real (closedBall z.1 (rad ρ α z)))
    - Real.log (ρ.snd.real (closedBall z.2 (rad ρ α z)))

/-- A centre at which everything used below holds. -/
structure Good (ρ : Measure (E × F)) (z : E × F) : Prop where
  sx : ∀ r, ρ.fst (sphere z.1 r) = 0
  sy : ∀ r, ρ.snd (sphere z.2 r) = 0
  pos : ∀ r, 0 < r → 0 < ρ (closedBall z r)

lemma ae_good (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (hμ : NullSpheres ρ.fst)
    (hν : NullSpheres ρ.snd) : ∀ᵐ z ∂ρ, Good ρ z := by
  have h1 : ∀ᵐ z ∂ρ, ∀ r, ρ.fst (sphere z.1 r) = 0 := ae_of_ae_map measurable_fst.aemeasurable hμ
  have h2 : ∀ᵐ z ∂ρ, ∀ r, ρ.snd (sphere z.2 r) = 0 := ae_of_ae_map measurable_snd.aemeasurable hν
  have h3 : ∀ᵐ z ∂ρ, ∀ r : ℝ, 0 < r → 0 < ρ (closedBall z r) := by
    filter_upwards [Measure.support_mem_ae (μ := ρ)] with z hz r hr
    exact Measure.mem_support_iff_forall z |>.1 hz _ (closedBall_mem_nhds z hr)
  filter_upwards [h1, h2, h3] with z a b c
  exact ⟨a, b, c⟩

/-! ## Ball masses -/

lemma joint_sphere_null (ρ : Measure (E × F)) {z : E × F} (h : Good ρ z) (r : ℝ) :
    ρ (sphere z r) = 0 := by
  have : sphere z r ⊆ Prod.fst ⁻¹' sphere z.1 r ∪ Prod.snd ⁻¹' sphere z.2 r := by
    intro w hw
    rw [mem_sphere, Prod.dist_eq] at hw
    rcases max_choice (dist w.1 z.1) (dist w.2 z.2) with h | h <;> rw [h] at hw
    · exact Or.inl hw
    · exact Or.inr hw
  refine measure_mono_null this (measure_union_null ?_ ?_)
  · have := h.sx r
    rwa [Measure.fst_apply isClosed_sphere.measurableSet] at this
  · have := h.sy r
    rwa [Measure.snd_apply isClosed_sphere.measurableSet] at this

/-- The mass of closed balls is continuous in the radius when spheres are null. -/
lemma continuous_ball {G : Type*} [PseudoMetricSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (c : G) (h : ∀ r, μ (sphere c r) = 0) :
    Continuous fun r => μ.real (closedBall c r) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  have key : Tendsto (fun s => ∫ w, (closedBall c s).indicator (fun _ => (1 : ℝ)) w ∂μ) (𝓝 r)
      (𝓝 (∫ w, (closedBall c r).indicator (fun _ => (1 : ℝ)) w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun s =>
        (measurable_const.indicator isClosed_closedBall.measurableSet).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun w => ?_) (integrable_const _) ?_
    · by_cases hw : w ∈ closedBall c s <;> simp [hw]
    · have : ∀ᵐ w ∂μ, w ∉ sphere c r := measure_eq_zero_iff_ae_notMem.1 (h r)
      filter_upwards [this] with w hw
      rw [mem_sphere] at hw
      rcases lt_or_gt_of_ne hw with hlt | hlt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_nhds hlt] with s hs
        rw [Set.indicator_of_mem (mem_closedBall.2 hlt.le),
          Set.indicator_of_mem (mem_closedBall.2 hs.le)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_nhds hlt] with s hs
        rw [Set.indicator_of_notMem (by simpa using hlt),
          Set.indicator_of_notMem (by simpa using hs)]
  have e : ∀ s, ∫ w, (closedBall c s).indicator (fun _ => (1 : ℝ)) w ∂μ = μ.real (closedBall c s) :=
    fun s => integral_indicator_one isClosed_closedBall.measurableSet
  simp only [e] at key
  exact key

lemma continuous_Fz (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (h : Good ρ z) :
    Continuous (Fz ρ z) :=
  continuous_ball ρ z (joint_sphere_null ρ h)

lemma Fz_mono (ρ : Measure (E × F)) [IsFiniteMeasure ρ] (z : E × F) : Monotone (Fz ρ z) :=
  fun _ _ h => measureReal_mono (closedBall_subset_closedBall h)

lemma Fz_zero (ρ : Measure (E × F)) {z : E × F} (h : Good ρ z) : Fz ρ z 0 = 0 := by
  have : closedBall z (0 : ℝ) = sphere z 0 := by
    ext w
    simp only [mem_closedBall, mem_sphere]
    exact ⟨fun h => le_antisymm h dist_nonneg, fun h => h.le⟩
  rw [Fz, this, measureReal_def, joint_sphere_null ρ h, ENNReal.toReal_zero]

lemma tendsto_Fz_atTop (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (z : E × F) :
    Tendsto (fun m : ℕ => Fz ρ z m) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := ρ)
    (s := fun m : ℕ => closedBall z (m : ℝ))
    (fun a b hab => closedBall_subset_closedBall (by exact_mod_cast hab))
  rw [iUnion_closedBall_nat, measure_univ] at h
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

/-- The defining properties of the radius `r_α(z)`. -/
lemma rad_spec (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (h : Good ρ z) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    Fz ρ z (rad ρ α z) = α ∧ 0 < rad ρ α z ∧ ∀ r < rad ρ α z, Fz ρ z r < α := by
  set S := {r | α ≤ Fz ρ z r} with hS
  have hne : S.Nonempty := by
    obtain ⟨m, hm⟩ := ((tendsto_Fz_atTop ρ z).eventually (eventually_gt_nhds h1)).exists
    exact ⟨m, hm.le⟩
  have hpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    by_contra hc
    have := Fz_mono ρ z (not_lt.1 hc)
    rw [Fz_zero ρ h] at this
    exact absurd (lt_of_lt_of_le h0 hr) (not_lt.2 this)
  have hbdd : BddBelow S := ⟨0, fun r hr => (hpos r hr).le⟩
  have hcl : IsClosed S := isClosed_le continuous_const (continuous_Fz ρ h)
  have hmem : rad ρ α z ∈ S := hcl.csInf_mem hne hbdd
  have hlt : ∀ r < rad ρ α z, Fz ρ z r < α := by
    intro r hr
    by_contra hc
    exact absurd (csInf_le hbdd (show r ∈ S from not_lt.1 hc)) (not_le.2 hr)
  have hr0 := hpos _ hmem
  refine ⟨le_antisymm ?_ hmem, hr0, hlt⟩
  have ht : Tendsto (Fz ρ z) (𝓝[<] rad ρ α z) (𝓝 (Fz ρ z (rad ρ α z))) :=
    ((continuous_Fz ρ h).tendsto _).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => (hlt r hr).le)

/-- `α` is regular at `z`: only one radius has ball mass `α`. -/
def Regular (ρ : Measure (E × F)) (α : ℝ) (z : E × F) : Prop :=
  ∀ r s, Fz ρ z r = α → Fz ρ z s = α → r = s

/-! ## Almost every `α` is regular -/

lemma measurable_Fz (ρ : Measure (E × F)) [SFinite ρ] (r : ℝ) :
    Measurable fun z => Fz ρ z r := by
  have hs : MeasurableSet {p : (E × F) × (E × F) | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have := measurable_measure_prodMk_left (ν := ρ) hs
  exact this.ennreal_toReal

lemma ae_regular (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] :
    ∀ᵐ α ∂(volume : Measure ℝ), ∀ᵐ z ∂ρ, Regular ρ α z := by
  set B : Set ((E × F) × ℝ) := ⋃ (q : ℚ) (s : ℚ) (_ : q < s),
    {p | Fz ρ p.1 q = p.2} ∩ {p | Fz ρ p.1 s = p.2} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      (measurableSet_eq_fun ((measurable_Fz ρ _).comp measurable_fst) measurable_snd).inter
        (measurableSet_eq_fun ((measurable_Fz ρ _).comp measurable_fst) measurable_snd)
  have h1 : ∀ᵐ z ∂ρ, ∀ᵐ α ∂(volume : Measure ℝ), (z, α) ∉ B := by
    refine Eventually.of_forall fun z => ?_
    have hc : {α : ℝ | (z, α) ∈ B}.Countable := by
      refine (Set.countable_range fun q : ℚ => Fz ρ z q).mono fun α hα => ?_
      simp only [hB, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff] at hα
      obtain ⟨q, _, _, hq, _⟩ := hα
      exact ⟨q, hq⟩
    exact hc.ae_notMem volume
  have h2 : ∀ᵐ α ∂(volume : Measure ℝ), ∀ᵐ z ∂ρ, (z, α) ∉ B :=
    (Measure.ae_ae_comm (p := fun z α => (z, α) ∉ B) hBm.compl).1 h1
  filter_upwards [h2] with α hα
  filter_upwards [hα] with z hz
  have key : ∀ r s, r < s → Fz ρ z r = α → Fz ρ z s = α → False := by
    intro r s hrs hr hs
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrs
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hq2
    have flat : ∀ u, r ≤ u → u ≤ s → Fz ρ z u = α := fun u h1 h2 =>
      le_antisymm (hs ▸ Fz_mono ρ z h2) (hr ▸ Fz_mono ρ z h1)
    apply hz
    simp only [hB, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨q, t, by exact_mod_cast ht1, flat _ hq1.le hq2.le, flat _ (hq1.trans ht1).le ht2.le⟩
  intro r s hr hs
  rcases lt_trichotomy r s with h | h | h
  · exact (key r s h hr hs).elim
  · exact h
  · exact (key s r h hs hr).elim

/-! ## No ties -/

section ties
variable {n : ℕ}

/-- If for almost all values of the other points the set of bad positions of point `q` is null, then
the sample almost surely avoids the bad set. -/
lemma ae_point_notMem {G : Type*} [MeasurableSpace G] (ρ : Measure G) [IsProbabilityMeasure ρ]
    (q : Fin (n + 1)) (S : Set (G × (Fin n → G))) (hS : MeasurableSet S)
    (h : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ), ρ {t | (t, w) ∈ S} = 0) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => ρ), (s q, (q.removeNth s : Fin n → G)) ∉ S := by
  have h0 : (ρ.prod (Measure.pi fun _ : Fin n => ρ)) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with w hw
    exact hw
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) q
  exact mp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h0)

/-- No ties in the X-distances, the Y-distances or the joint distances round any centre. -/
lemma ae_distinct (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (hμ : NullSpheres ρ.fst)
    (hν : NullSpheres ρ.snd) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => ρ), ∀ i,
      Function.Injective (dist' (fun m => (s m).1) i) ∧
      Function.Injective (dist' (fun m => (s m).2) i) ∧
      Function.Injective (joint (dist' (fun m => (s m).1) i) (dist' (fun m => (s m).2) i)) := by
  have : IsProbabilityMeasure ρ.fst := by infer_instance
  have : IsProbabilityMeasure ρ.snd := by infer_instance
  rw [ae_all_iff]
  intro i
  have mpx : MeasurePreserving (fun (s : Fin (n + 1) → E × F) m => (s m).1)
      (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ.fst) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_fst, rfl⟩
  have mpy : MeasurePreserving (fun (s : Fin (n + 1) → E × F) m => (s m).2)
      (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ.snd) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_snd, rfl⟩
  have hx := mpx.quasiMeasurePreserving.ae (ae_dist'_injective ρ.fst hμ i)
  have hy := mpy.quasiMeasurePreserving.ae (ae_dist'_injective ρ.snd hν i)
  have hj : ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => ρ), ∀ j l : Fin n, j ≠ l →
      joint (dist' (fun m => (s m).1) i) (dist' (fun m => (s m).2) i) j
        ≠ joint (dist' (fun m => (s m).1) i) (dist' (fun m => (s m).2) i) l := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro l
    by_cases h : j = l
    · exact Eventually.of_forall fun _ h' => absurd h h'
    set q := i.succAbove j with hq
    have hqi : q ≠ i := Fin.succAbove_ne _ _
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hqi)
    have hql : i.succAbove l ≠ q := fun e => h (Fin.succAbove_right_injective e.symm)
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hql
    set g : (Fin n → E × F) → ℝ := fun w => max ‖(w l').1 - (w i').1‖ ‖(w l').2 - (w i').2‖ with hg
    have hgm : Measurable g := by fun_prop
    set S : Set ((E × F) × (Fin n → E × F)) :=
      {p | max ‖p.1.1 - (p.2 i').1‖ ‖p.1.2 - (p.2 i').2‖ = g p.2} with hS
    have hSm : MeasurableSet S := by
      refine measurableSet_eq_fun
        (f := fun p : (E × F) × (Fin n → E × F) =>
          max ‖p.1.1 - (p.2 i').1‖ ‖p.1.2 - (p.2 i').2‖)
        (g := fun p : (E × F) × (Fin n → E × F) => g p.2) (by fun_prop) (hgm.comp measurable_snd)
    have hsec : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ), ρ {t | (t, w) ∈ S} = 0 := by
      have mp := measurePreserving_eval (fun _ : Fin n => ρ) i'
      have hz : ∀ᵐ z ∂ρ, (∀ r, ρ.fst (sphere z.1 r) = 0) ∧ ∀ r, ρ.snd (sphere z.2 r) = 0 :=
        (ae_of_ae_map measurable_fst.aemeasurable hμ).and
          (ae_of_ae_map measurable_snd.aemeasurable hν)
      filter_upwards [mp.quasiMeasurePreserving.ae hz] with w hw
      have : {t | (t, w) ∈ S} ⊆ Prod.fst ⁻¹' sphere (w i').1 (g w)
          ∪ Prod.snd ⁻¹' sphere (w i').2 (g w) := by
        intro t ht
        simp only [hS, Set.mem_setOf_eq] at ht
        rcases max_choice ‖t.1 - (w i').1‖ ‖t.2 - (w i').2‖ with h | h <;> rw [h] at ht
        · exact Or.inl (by simpa [dist_eq_norm] using ht)
        · exact Or.inr (by simpa [dist_eq_norm] using ht)
      refine measure_mono_null this (measure_union_null ?_ ?_)
      · have := hw.1 (g w)
        rwa [Measure.fst_apply isClosed_sphere.measurableSet] at this
      · have := hw.2 (g w)
        rwa [Measure.snd_apply isClosed_sphere.measurableSet] at this
    filter_upwards [ae_point_notMem ρ q S hSm hsec] with s hs
    intro _ he
    apply hs
    simp only [hS, hg, Set.mem_setOf_eq, Fin.removeNth_apply, hi', hl']
    simpa [joint, dist', ← hq] using he
  filter_upwards [hx, hy, hj] with s h1 h2 h3
  refine ⟨h1, h2, fun a b hab => ?_⟩
  by_contra hne
  exact h3 a b hne hab

end ties

/-! ## The mean as an integral over one centre -/

lemma dist'_eq_dX {n : ℕ} (s : Fin (n + 1) → E × F) (i : Fin (n + 1)) :
    dist' (fun m => (s m).1) i = dX (s i) (i.removeNth s) ∧
      dist' (fun m => (s m).2) i = dY (s i) (i.removeNth s) :=
  ⟨rfl, rfl⟩

section meas
variable {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
include hk hkn

lemma measurable_V {Ω : Type*} [MeasurableSpace Ω] {z : Ω → E × F} {w : Ω → Fin n → E × F}
    (hz : Measurable z) (hw : Measurable w) : Measurable fun ω => V n k (z ω) (w ω) := by
  have ha : ∀ j, Measurable fun ω => dX (z ω) (w ω) j := fun j => by
    unfold dX; fun_prop
  have hb : ∀ j, Measurable fun ω => dY (z ω) (w ω) j := fun j => by
    unfold dY; fun_prop
  unfold V
  exact measurable_const.sub
    (((Measurable.of_discrete (f := fun c : ℕ => psi (c + 1))).comp
        (measurable_nX hk hkn ha hb)).add
      ((Measurable.of_discrete (f := fun c : ℕ => psi (c + 1))).comp
        (measurable_nY hk hkn ha hb)))

lemma integrable_V {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {z : Ω → E × F} {w : Ω → Fin n → E × F} (hz : Measurable z) (hw : Measurable w) :
    Integrable (fun ω => V n k (z ω) (w ω)) P := by
  have ha : ∀ j, Measurable fun ω => dX (z ω) (w ω) j := fun j => by
    unfold dX; fun_prop
  have hb : ∀ j, Measurable fun ω => dY (z ω) (w ω) j := fun j => by
    unfold dY; fun_prop
  unfold V
  exact (integrable_const _).sub
    ((integrable_of_count (n := n) P (fun c => psi (c + 1)) (measurable_nX hk hkn ha hb)
        fun _ => card_fin_le _).add
      (integrable_of_count (n := n) P (fun c => psi (c + 1)) (measurable_nY hk hkn ha hb)
        fun _ => card_fin_le _))

variable (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]

lemma I1_eq_prod :
    I1 ρ n k = ∫ p, V n k p.1 p.2 ∂(ρ.prod (Measure.pi fun _ : Fin n => ρ)) := by
  set P := Measure.pi fun _ : Fin (n + 1) => ρ with hP
  have mp : ∀ i : Fin (n + 1), MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E × F) i) P
      (ρ.prod (Measure.pi fun _ : Fin n => ρ)) :=
    fun i => measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) i
  have hint : ∀ i : Fin (n + 1), Integrable (fun s => V n k (s i) (i.removeNth s)) P := fun i =>
    integrable_V hk hkn P (z := fun s => s i) (w := fun s => i.removeNth s)
      (measurable_pi_apply i) (Measurable.of_eval fun j => measurable_pi_apply _)
  have heq : ∀ i : Fin (n + 1), ∫ s, V n k (s i) (i.removeNth s) ∂P
      = ∫ p, V n k p.1 p.2 ∂(ρ.prod (Measure.pi fun _ : Fin n => ρ)) := fun i =>
    (mp i).integral_comp' (fun p => V n k p.1 p.2)
  have hsum : ∀ s : Fin (n + 1) → E × F, ksg1 k (fun i => (s i).1) (fun i => (s i).2)
      = ((n : ℝ) + 1)⁻¹ * ∑ i, V n k (s i) (i.removeNth s) := by
    intro s
    unfold ksg1 V
    simp_rw [← (dist'_eq_dX s _).1, ← (dist'_eq_dX s _).2]
    rw [sum_sub_distrib (f := fun _ : Fin (n + 1) => psi k + psi (n + 1)), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  unfold I1
  simp_rw [hsum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i, sum_congr rfl fun i _ => heq i,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

end meas

/-! ## One infinite sample -/

/-- The law of one infinite sample. -/
noncomputable abbrev seqLaw (ρ : Measure (E × F)) : Measure (ℕ → E × F) :=
  Measure.infinitePi fun _ => ρ

/-- The first `n` points of an infinite sample. -/
def first (n : ℕ) (ω : ℕ → E × F) : Fin n → E × F := fun j => ω j

lemma measurable_first (n : ℕ) : Measurable (first (E := E) (F := F) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma first_preserving (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving (first n) (seqLaw ρ) (Measure.pi fun _ : Fin n => ρ) := by
  refine ⟨measurable_first n, ?_⟩
  have h : iIndepFun (fun (j : Fin n) (ω : ℕ → E × F) => ω j) (seqLaw ρ) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => x)
      (fun _ => measurable_id)).precomp Fin.val_injective
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin n =>
    (measurable_pi_apply (j : ℕ)).aemeasurable)).1 h
  change (seqLaw ρ).map (fun ω (j : Fin n) => ω j) = _
  rw [this]
  congr 1
  funext j
  exact Measure.infinitePi_map_eval (fun _ : ℕ => ρ) j

/-- The strong law of large numbers for the number of points falling in a set. -/
lemma ae_tendsto_freq (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {A : Set (E × F)}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    ∀ᵐ ω ∂(seqLaw ρ), Tendsto (fun n : ℕ => (#{j : Fin n | ω j ∈ A} : ℝ) / n) atTop
      (𝓝 (ρ.real A)) := by
  set f : E × F → ℝ := A.indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator hA
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → E × F) => f (ω j)) (seqLaw ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => f x) (fun _ => hfm)
  have mp : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → E × F => ω j) (seqLaw ρ) ρ := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j
  have hint : Integrable (fun ω : ℕ → E × F => f (ω 0)) (seqLaw ρ) :=
    (mp 0).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hA)
  have h := strong_law_ae_real (fun (j : ℕ) (ω : ℕ → E × F) => f (ω j)) hint
    (fun i j hij => hind.indepFun hij)
    (fun j => IdentDistrib.comp ⟨(mp j).measurable.aemeasurable, (mp 0).measurable.aemeasurable,
      by rw [(mp j).map_eq, (mp 0).map_eq]⟩ hfm)
  have he : ∫ ω, f (ω 0) ∂(seqLaw ρ) = ρ.real A := by
    have := integral_map (μ := seqLaw ρ) (mp 0).measurable.aemeasurable (f := f)
      hfm.aestronglyMeasurable
    rw [(mp 0).map_eq] at this
    rw [← this]
    exact integral_indicator_one hA
  rw [he] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ω j)), ← sum_boole]
  exact sum_congr rfl fun j _ => by simp only [hf, Set.indicator_apply]

/-! ## Asymptotics of `psi` -/

lemma psi_nat_succ (m : ℕ) : psi (m + 1) = (harmonic m : ℝ) - Real.eulerMascheroniConstant := by
  rw [psi_succ]
  congr 1
  unfold H harmonic
  push_cast
  rfl

lemma tendsto_psi_succ_sub_log :
    Tendsto (fun m : ℕ => psi (m + 1) - Real.log ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have h := Real.tendsto_harmonic_sub_log_add_one.sub_const Real.eulerMascheroniConstant
  rw [sub_self] at h
  refine h.congr fun m => ?_
  rw [psi_nat_succ]; ring

lemma tendsto_psi_sub_log : Tendsto (fun m : ℕ => psi m - Real.log m) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine tendsto_psi_succ_sub_log.congr fun m => ?_
  push_cast; ring

lemma psi_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : psi a ≤ psi b := by
  rw [psi_pos ha, psi_pos (le_trans ha hab)]
  have : H (a - 1) ≤ H (b - 1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
  linarith

lemma psi_sub_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    psi (n + 1) - psi k ≤ ((n : ℝ) + 1) / k := by
  rw [psi_succ, psi_pos hk]
  have e : H n - H (k - 1) = ∑ t ∈ Ico (k - 1) n, ((t : ℝ) + 1)⁻¹ := by
    unfold H
    rw [sum_Ico_eq_sub _ (by omega : k - 1 ≤ n)]
  have b : ∑ t ∈ Ico (k - 1) n, ((t : ℝ) + 1)⁻¹ ≤ ∑ _t ∈ Ico (k - 1) n, (k : ℝ)⁻¹ := by
    refine sum_le_sum fun t ht => ?_
    rw [mem_Ico] at ht
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    refine inv_anti₀ hk0 ?_
    exact_mod_cast (by omega : k ≤ t + 1)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← e] at b
  have : ((n - (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (by omega : n - (k - 1) ≤ n + 1)
  have h2 := mul_le_mul_of_nonneg_right this (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [div_eq_mul_inv]
  linarith

/-- The bound `|V| ≤ psi(n+1) - psi(k)` when the joint distances are all different. -/
lemma abs_V_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (z : E × F) (w : Fin n → E × F)
    (h : Function.Injective (joint (dX z w) (dY z w))) :
    |V n k z w| ≤ psi (n + 1) - psi k := by
  set a := dX z w with ha
  set b := dY z w with hb
  have low : ∀ c : Fin n → ℝ, (∀ j, c j ≤ joint a b j) → k - 1 ≤ #{j | c j < kth k (joint a b)} := by
    intro c hc
    obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint a b)
    rw [← (eq_kth_iff hk hkn h p).1 hp, hp]
    refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt (hc j) hj
  have hX : k - 1 ≤ nX k a b := low a fun j => le_max_left _ _
  have hY : k - 1 ≤ nY k a b := low b fun j => le_max_right _ _
  have hXn : nX k a b ≤ n := card_fin_le _
  have hYn : nY k a b ≤ n := card_fin_le _
  have x1 := psi_mono hk (show k ≤ nX k a b + 1 by omega)
  have x2 := psi_mono (show 1 ≤ nX k a b + 1 by omega) (show nX k a b + 1 ≤ n + 1 by omega)
  have y1 := psi_mono hk (show k ≤ nY k a b + 1 by omega)
  have y2 := psi_mono (show 1 ≤ nY k a b + 1 by omega) (show nY k a b + 1 ≤ n + 1 by omega)
  unfold V
  rw [← ha, ← hb, abs_le]
  constructor <;> linarith

/-! ## The limit -/

/-- `k = ⌊αN⌋` with `N = n + 1`. -/
noncomputable def kfrac (α : ℝ) (n : ℕ) : ℕ := ⌊α * ((n : ℝ) + 1)⌋₊

lemma tendsto_kfrac_div {α : ℝ} (h0 : 0 < α) :
    Tendsto (fun n => (kfrac α n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 α) := by
  have h : Tendsto (fun n : ℕ => α * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop h0
  have := (tendsto_nat_floor_div_atTop (R := ℝ)).comp h
  have h2 := this.mul_const α
  rw [one_mul] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, kfrac]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma eventually_kfrac {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∀ᶠ n in atTop, 1 ≤ kfrac α n ∧ kfrac α n ≤ n ∧ ((n : ℝ) + 1) / kfrac α n ≤ 2 / α := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [h.eventually_ge_atTop (2 / α), (tendsto_kfrac_div h0).eventually
    (eventually_gt_nhds (show α / 2 < α by linarith)),
    (tendsto_kfrac_div h0).eventually (eventually_lt_nhds h1)] with n hn h2 h3
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn1] at h2
  rw [div_lt_one hn1] at h3
  have h4 : 1 ≤ α / 2 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ h0] at hn
    nlinarith
  have hk : (1 : ℝ) ≤ kfrac α n := by linarith
  refine ⟨by exact_mod_cast hk, ?_, ?_⟩
  · have : kfrac α n < n + 1 := by exact_mod_cast h3
    omega
  · rw [div_le_div_iff₀ (by linarith) h0]
    nlinarith

lemma tendsto_kfrac_atTop {α : ℝ} (h0 : 0 < α) : Tendsto (kfrac α) atTop atTop := by
  have h : Tendsto (fun n : ℕ => α * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop h0
  exact tendsto_nat_floor_atTop.comp h

/-- Marginal frequencies below a random threshold: if the counts at fixed radii converge to a
continuous function and the threshold converges, the strict count below the threshold converges. -/
lemma tendsto_count_below (c : ℕ → ℝ) (M : ℝ → ℝ) (hM : Continuous M) (r : ℝ)
    (d : ℕ → ℝ) (eps : ℕ → ℝ)
    (lim : ∀ m : ℕ, Tendsto (fun n : ℕ => (#{j : Fin n | d j ≤ r - 1 / ((m : ℝ) + 1)} : ℝ) / n)
        atTop (𝓝 (M (r - 1 / ((m : ℝ) + 1))))
      ∧ Tendsto (fun n : ℕ => (#{j : Fin n | d j ≤ r + 1 / ((m : ℝ) + 1)} : ℝ) / n)
        atTop (𝓝 (M (r + 1 / ((m : ℝ) + 1)))))
    (sand : ∀ m : ℕ, ∀ᶠ n in atTop, r - 1 / ((m : ℝ) + 1) < eps n ∧ eps n ≤ r + 1 / ((m : ℝ) + 1))
    (hc : ∀ n, c n = (#{j : Fin n | d j < eps n} : ℝ)) :
    Tendsto (fun n => c n / n) atTop (𝓝 (M r)) := by
  have hm : Tendsto (fun m : ℕ => M (r - 1 / ((m : ℝ) + 1))) atTop (𝓝 (M r)) := by
    have := (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    exact (hM.tendsto r).comp this
  have hp : Tendsto (fun m : ℕ => M (r + 1 / ((m : ℝ) + 1))) atTop (𝓝 (M r)) := by
    have := (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at this
    exact (hM.tendsto r).comp this
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨m, hm'⟩ := (hm.eventually (eventually_gt_nhds ha)).exists
    filter_upwards [(lim m).1.eventually (eventually_gt_nhds hm'), sand m] with n h1 h2
    refine lt_of_lt_of_le h1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [hc]
    refine Nat.cast_le.2 (card_le_card fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hj h2.1
  · obtain ⟨m, hm'⟩ := (hp.eventually (eventually_lt_nhds ha)).exists
    filter_upwards [(lim m).2.eventually (eventually_lt_nhds hm'), sand m] with n h1 h2
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) h1
    rw [hc]
    refine Nat.cast_le.2 (card_le_card fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact le_trans hj.le h2.2

lemma tendsto_succ_div_succ {c : ℕ → ℕ} {L : ℝ} (h : Tendsto (fun n => (c n : ℝ) / n) atTop (𝓝 L)) :
    Tendsto (fun n => ((c n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
  have h1 := tendsto_natCast_div_add_atTop (1 : ℝ)
  have h2 := (h.mul h1).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_one, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma tendsto_V (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] {z : E × F} (hz : Good ρ z) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hreg : Regular ρ α z) :
    ∀ᵐ ω ∂(seqLaw ρ),
      Tendsto (fun n => V n (kfrac α n) z (first n ω)) atTop (𝓝 (phi ρ α z)) := by
  classical
  obtain ⟨hF, hr0, hlt⟩ := rad_spec ρ hz h0 h1
  set r := rad ρ α z with hr
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδ
  have hδ0 : ∀ m, 0 < δ m := fun m => by positivity
  have hgt : ∀ s, r < s → α < Fz ρ z s := by
    intro s hs
    refine lt_of_le_of_ne (hF ▸ Fz_mono ρ z hs.le) fun h => ?_
    exact absurd (hreg r s hF h.symm) hs.ne
  -- the counts at the fixed radii
  have hJ : ∀ᵐ ω ∂(seqLaw ρ), ∀ s : ℕ → ℝ, (∀ m, s m = r - δ m) ∨ (∀ m, s m = r + δ m) → ∀ m,
      Tendsto (fun n : ℕ => (#{j : Fin n | ω j ∈ closedBall z (s m)} : ℝ) / n) atTop
        (𝓝 (Fz ρ z (s m))) ∧
      Tendsto (fun n : ℕ => (#{j : Fin n | (ω j).1 ∈ closedBall z.1 (s m)} : ℝ) / n) atTop
        (𝓝 (ρ.fst.real (closedBall z.1 (s m)))) ∧
      Tendsto (fun n : ℕ => (#{j : Fin n | (ω j).2 ∈ closedBall z.2 (s m)} : ℝ) / n) atTop
        (𝓝 (ρ.snd.real (closedBall z.2 (s m)))) := by
    have one : ∀ t : ℝ, ∀ᵐ ω ∂(seqLaw ρ),
        Tendsto (fun n : ℕ => (#{j : Fin n | ω j ∈ closedBall z t} : ℝ) / n) atTop
          (𝓝 (Fz ρ z t)) ∧
        Tendsto (fun n : ℕ => (#{j : Fin n | (ω j).1 ∈ closedBall z.1 t} : ℝ) / n) atTop
          (𝓝 (ρ.fst.real (closedBall z.1 t))) ∧
        Tendsto (fun n : ℕ => (#{j : Fin n | (ω j).2 ∈ closedBall z.2 t} : ℝ) / n) atTop
          (𝓝 (ρ.snd.real (closedBall z.2 t))) := by
      intro t
      have a := ae_tendsto_freq ρ (A := closedBall z t) isClosed_closedBall.measurableSet
      have b := ae_tendsto_freq ρ (A := Prod.fst ⁻¹' closedBall z.1 t)
        (measurable_fst isClosed_closedBall.measurableSet)
      have c := ae_tendsto_freq ρ (A := Prod.snd ⁻¹' closedBall z.2 t)
        (measurable_snd isClosed_closedBall.measurableSet)
      have eb : ρ.real (Prod.fst ⁻¹' closedBall z.1 t) = ρ.fst.real (closedBall z.1 t) := by
        rw [measureReal_def, measureReal_def, Measure.fst_apply isClosed_closedBall.measurableSet]
      have ec : ρ.real (Prod.snd ⁻¹' closedBall z.2 t) = ρ.snd.real (closedBall z.2 t) := by
        rw [measureReal_def, measureReal_def, Measure.snd_apply isClosed_closedBall.measurableSet]
      rw [eb] at b
      rw [ec] at c
      filter_upwards [a, b, c] with ω ha hb hc
      exact ⟨ha, hb, hc⟩
    have both : ∀ᵐ ω ∂(seqLaw ρ), ∀ m : ℕ, _ ∧ _ :=
      ae_all_iff.2 fun m => (one (r - δ m)).and (one (r + δ m))
    filter_upwards [both] with ω hω s hs m
    rcases hs with hs | hs <;> rw [hs m]
    exacts [(hω m).1, (hω m).2]
  filter_upwards [hJ] with ω hω
  have low := hω (fun m => r - δ m) (Or.inl fun _ => rfl)
  have high := hω (fun m => r + δ m) (Or.inr fun _ => rfl)
  set a : ∀ n, Fin n → ℝ := fun n => dX z (first n ω) with ha
  set b : ∀ n, Fin n → ℝ := fun n => dY z (first n ω) with hb
  set k : ℕ → ℕ := kfrac α with hk
  set eps : ℕ → ℝ := fun n => kth (k n) (joint (a n) (b n)) with heps
  have hball : ∀ (n : ℕ) (t : ℝ), #{j : Fin n | joint (a n) (b n) j ≤ t}
      = #{j : Fin n | ω j ∈ closedBall z t} := by
    intro n t
    congr 1
    refine filter_congr fun j _ => ?_
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    rfl
  have hfrac : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 α) := by
    have h := fun h1 => (tendsto_kfrac_div h0).mul
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ h1)
    have h' := h (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one, mul_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [hk]
    field_simp
  have sand : ∀ m : ℕ, ∀ᶠ n in atTop, r - δ m < eps n ∧ eps n ≤ r + δ m := by
    intro m
    have h2 : Fz ρ z (r - δ m) < α := hlt _ (by linarith [hδ0 m])
    have h3 : α < Fz ρ z (r + δ m) := hgt _ (by linarith [hδ0 m])
    obtain ⟨u, hu1, hu2⟩ := exists_between h2
    obtain ⟨v, hv1, hv2⟩ := exists_between h3
    filter_upwards [eventually_kfrac h0 h1, eventually_gt_atTop 0,
      (low m).1.eventually (eventually_lt_nhds hu1), (high m).1.eventually (eventually_gt_nhds hv2),
      hfrac.eventually (eventually_gt_nhds hu2), hfrac.eventually (eventually_lt_nhds hv1)]
      with n hn hn0 c1 c2 c3 c4
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    constructor
    · rw [heps]
      simp only
      rw [lt_kth_iff hn.1 hn.2.1, hball]
      have := lt_trans c1 c3
      rw [div_lt_div_iff_of_pos_right hn'] at this
      exact_mod_cast this
    · rw [heps]
      simp only
      rw [kth_le_iff hn.1 hn.2.1, hball]
      have := lt_trans c4 c2
      rw [div_lt_div_iff_of_pos_right hn'] at this
      exact_mod_cast this.le
  set mx : ℝ → ℝ := fun t => ρ.fst.real (closedBall z.1 t) with hmx
  set my : ℝ → ℝ := fun t => ρ.snd.real (closedBall z.2 t) with hmy
  have cx : Continuous mx := continuous_ball ρ.fst z.1 hz.sx
  have cy : Continuous my := continuous_ball ρ.snd z.2 hz.sy
  have hax : ∀ (n : ℕ) (t : ℝ), #{j : Fin n | ‖(ω j).1 - z.1‖ ≤ t}
      = #{j : Fin n | (ω j).1 ∈ closedBall z.1 t} := by
    intro n t
    congr 1
    refine filter_congr fun j _ => ?_
    rw [mem_closedBall, dist_eq_norm]
  have hby : ∀ (n : ℕ) (t : ℝ), #{j : Fin n | ‖(ω j).2 - z.2‖ ≤ t}
      = #{j : Fin n | (ω j).2 ∈ closedBall z.2 t} := by
    intro n t
    congr 1
    refine filter_congr fun j _ => ?_
    rw [mem_closedBall, dist_eq_norm]
  have tx : Tendsto (fun n => (nX (k n) (a n) (b n) : ℝ) / n) atTop (𝓝 (mx r)) := by
    refine tendsto_count_below _ mx cx r (fun j => ‖(ω j).1 - z.1‖) eps (fun m => ?_) sand
      (fun n => rfl)
    simp only [hax]
    exact ⟨(low m).2.1, (high m).2.1⟩
  have ty : Tendsto (fun n => (nY (k n) (a n) (b n) : ℝ) / n) atTop (𝓝 (my r)) := by
    refine tendsto_count_below _ my cy r (fun j => ‖(ω j).2 - z.2‖) eps (fun m => ?_) sand
      (fun n => rfl)
    simp only [hby]
    exact ⟨(low m).2.2, (high m).2.2⟩
  have pos : α ≤ mx r ∧ α ≤ my r := by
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
  have mx0 : 0 < mx r := lt_of_lt_of_le h0 pos.1
  have my0 : 0 < my r := lt_of_lt_of_le h0 pos.2
  -- assemble
  have lim_count : ∀ (c : ℕ → ℕ) (L : ℝ), 0 < L → Tendsto (fun n => (c n : ℝ) / n) atTop (𝓝 L) →
      Tendsto (fun n => psi (c n + 1) - Real.log ((c n : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.log (((c n : ℝ) + 1) / ((n : ℝ) + 1))) atTop (𝓝 (Real.log L)) := by
    intro c L hL h
    have hc : Tendsto c atTop atTop := by
      have : Tendsto (fun n => (c n : ℝ) / n * n) atTop atTop :=
        h.pos_mul_atTop hL tendsto_natCast_atTop_atTop
      refine tendsto_natCast_atTop_iff.1 (this.congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    exact ⟨tendsto_psi_succ_sub_log.comp hc,
      (tendsto_succ_div_succ h).log hL.ne'⟩
  obtain ⟨x1, x2⟩ := lim_count _ _ mx0 tx
  obtain ⟨y1, y2⟩ := lim_count _ _ my0 ty
  have k1 : Tendsto (fun n => psi (k n) - Real.log (k n)) atTop (𝓝 0) :=
    tendsto_psi_sub_log.comp (tendsto_kfrac_atTop h0)
  have k2 : Tendsto (fun n => Real.log ((k n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (Real.log α)) :=
    (tendsto_kfrac_div h0).log h0.ne'
  have n1 := tendsto_psi_succ_sub_log
  have total := (((((k1.add n1).sub x1).sub y1).add k2).sub x2).sub y2
  have e : (0 : ℝ) + 0 - 0 - 0 + Real.log α - Real.log (mx r) - Real.log (my r)
      = phi ρ α z := by
    simp only [phi, ← hr, hmx, hmy]; ring
  rw [e] at total
  refine total.congr' ?_
  filter_upwards [eventually_kfrac h0 h1] with n hn
  have hk0 : (k n : ℝ) ≠ 0 := by
    have : 1 ≤ k n := hn.1
    exact_mod_cast (by omega : k n ≠ 0)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hx1 : ((nX (k n) (a n) (b n) : ℝ) + 1) ≠ 0 := by positivity
  have hy1 : ((nY (k n) (a n) (b n) : ℝ) + 1) ≠ 0 := by positivity
  unfold V
  rw [Real.log_div hk0 hn1, Real.log_div hx1 hn1, Real.log_div hy1 hn1]
  simp only [ha, hb]
  ring

/-- **Step 1 of Theorem 2.** For an `α` that is regular at almost every centre,
`I1(N, ⌊αN⌋) → E φ_α(Z)`, and `φ_α` is integrable. -/
theorem tendsto_I1 (ρ : Measure (E × F)) [IsProbabilityMeasure ρ] (hμ : NullSpheres ρ.fst)
    (hν : NullSpheres ρ.snd) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hreg : ∀ᵐ z ∂ρ, Regular ρ α z) :
    Integrable (phi ρ α) ρ ∧
      Tendsto (fun n => I1 ρ n (kfrac α n)) atTop (𝓝 (∫ z, phi ρ α z ∂ρ)) := by
  set g : ℕ → E × F → ℝ := fun n z =>
    ∫ w, V n (kfrac α n) z w ∂(Measure.pi fun _ : Fin n => ρ) with hg
  have hdist : ∀ n, ∀ᵐ z ∂ρ, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ),
      Function.Injective (joint (dX z w) (dY z w)) := by
    intro n
    have h := ae_distinct (n := n) ρ hμ hν
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0).symm
    have h' := mp.quasiMeasurePreserving.ae h
    refine Measure.ae_ae_of_ae_prod (μ := ρ) (ν := Measure.pi fun _ : Fin n => ρ)
      (p := fun q => Function.Injective (joint (dX q.1 q.2) (dY q.1 q.2))) ?_
    filter_upwards [h'] with p hp
    have := (hp 0).2.2
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E × F) 0).symm p
        = Fin.cons p.1 p.2 := by
      change Fin.insertNth (α := fun _ => E × F) 0 p.1 p.2 = _
      rw [Fin.insertNth_zero']
    rw [e] at this
    exact this
  have bound : ∀ᶠ n in atTop, ∀ᵐ z ∂ρ, ‖g n z‖ ≤ 2 / α := by
    filter_upwards [eventually_kfrac h0 h1] with n hn
    filter_upwards [hdist n] with z hz
    have : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ), ‖V n (kfrac α n) z w‖ ≤ 2 / α := by
      filter_upwards [hz] with w hw
      exact le_trans (abs_V_le hn.1 hn.2.1 z w hw) (le_trans (psi_sub_le hn.1 hn.2.1) hn.2.2)
    exact le_trans (norm_integral_le_of_norm_le_const this) (by simp)
  have lim : ∀ᵐ z ∂ρ, Tendsto (fun n => g n z) atTop (𝓝 (phi ρ α z)) := by
    have all : ∀ᵐ z ∂ρ, ∀ n, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ρ),
        Function.Injective (joint (dX z w) (dY z w)) := ae_all_iff.2 hdist
    filter_upwards [ae_good ρ hμ hν, hreg, all] with z hz hr hd
    have dct : Tendsto (fun n => ∫ ω, V n (kfrac α n) z (first n ω) ∂(seqLaw ρ)) atTop
        (𝓝 (∫ _ω, phi ρ α z ∂(seqLaw ρ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 / α) ?_ ?_
        (integrable_const _) (tendsto_V ρ hz h0 h1 hr)
      · filter_upwards [eventually_kfrac h0 h1] with n hn
        exact (measurable_V hn.1 hn.2.1 (z := fun _ => z) (w := first n) measurable_const
          (measurable_first n)).aestronglyMeasurable
      · filter_upwards [eventually_kfrac h0 h1] with n hn
        filter_upwards [(first_preserving ρ n).quasiMeasurePreserving.ae (hd n)] with ω hω
        exact le_trans (abs_V_le hn.1 hn.2.1 z _ hω) (le_trans (psi_sub_le hn.1 hn.2.1) hn.2.2)
    rw [integral_const, probReal_univ, one_smul] at dct
    refine dct.congr' ?_
    filter_upwards [eventually_kfrac h0 h1] with n hn
    have mp := first_preserving ρ n
    have := integral_map (μ := seqLaw ρ) mp.measurable.aemeasurable
      (f := fun w => V n (kfrac α n) z w)
      (measurable_V hn.1 hn.2.1 (z := fun _ => z) (w := fun w => w) measurable_const
        measurable_id).aestronglyMeasurable
    rw [mp.map_eq] at this
    exact this.symm
  have meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) ρ := by
    filter_upwards [eventually_kfrac h0 h1] with n hn
    exact ((measurable_V hn.1 hn.2.1 (z := Prod.fst) (w := Prod.snd) measurable_fst
      measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin n => ρ)).aestronglyMeasurable
  have hphi : AEStronglyMeasurable (phi ρ α) ρ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 meas
    exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => g (n + N))
      (fun n => hN _ (by omega))
      (lim.mono fun z hz => hz.comp (tendsto_add_atTop_nat N))
  have hbd : ∀ᵐ z ∂ρ, ‖phi ρ α z‖ ≤ 2 / α := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 bound
    have : ∀ᵐ z ∂ρ, ∀ n, N ≤ n → ‖g n z‖ ≤ 2 / α := by
      rw [ae_all_iff]
      intro n
      by_cases h : N ≤ n
      · exact (hN n h).mono fun z hz _ => hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    filter_upwards [this, lim] with z hz hl
    exact le_of_tendsto hl.norm (eventually_atTop.2 ⟨N, hz⟩)
  refine ⟨Integrable.of_bound hphi _ hbd, ?_⟩
  have dct := tendsto_integral_filter_of_dominated_convergence (fun _ => 2 / α) meas bound
    (integrable_const _) lim
  refine dct.congr' ?_
  filter_upwards [eventually_kfrac h0 h1] with n hn
  rw [I1_eq_prod hn.1 hn.2.1 ρ, integral_prod]
  exact integrable_V hn.1 hn.2.1 _ (z := Prod.fst) (w := Prod.snd) measurable_fst measurable_snd

end SB10
