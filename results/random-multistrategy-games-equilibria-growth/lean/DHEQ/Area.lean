import Mathlib

/-! Area formula counting preimages, in equal finite dimensions. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace DHEQ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem locInj {F : E → E} {F' : E → E →L[ℝ] E} (hF : ∀ x, HasStrictFDerivAt F (F' x) x)
    {x : E} (hx : (F' x).det ≠ 0) : ∃ V ∈ nhds x, InjOn F V := by
  let e := (F' x).toContinuousLinearEquivOfDetNeZero hx
  have h : HasStrictFDerivAt F (e : E →L[ℝ] E) x := by
    have : (e : E →L[ℝ] E) = F' x := by ext; rfl
    rw [this]; exact hF x
  let H := h.toOpenPartialHomeomorph F
  exact ⟨H.source, H.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, H.injOn⟩

theorem encard_eq_tsum {F : E → E} {P : ℕ → Set E}
    (hd : Pairwise (Function.onFun Disjoint P)) (hi : ∀ n, InjOn F (P n)) (y : E) :
    ((((⋃ n, P n) ∩ F ⁻¹' {y}).encard : ℕ∞) : ℝ≥0∞) = ∑' n, (F '' P n).indicator 1 y := by
  have h1 : ∀ n, ((P n ∩ F ⁻¹' {y}).encard : ℝ≥0∞) = (F '' P n).indicator 1 y := by
    intro n
    by_cases hy : y ∈ F '' P n
    · obtain ⟨x, hx, rfl⟩ := hy
      have : P n ∩ F ⁻¹' {F x} = {x} := by
        ext z; constructor
        · rintro ⟨hz, h⟩; exact hi n hz hx h
        · rintro rfl; exact ⟨hx, rfl⟩
      rw [this, indicator_of_mem (mem_image_of_mem F hx)]; simp
    · have : P n ∩ F ⁻¹' {y} = ∅ := by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        rintro hz rfl; exact hy (mem_image_of_mem F hz)
      rw [this, indicator_of_notMem hy]; simp
  have hs : ∀ n, (P n ∩ F ⁻¹' {y}).Subsingleton := fun n a ha b hb =>
    hi n ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h3 : ∀ n, ((P n ∩ F ⁻¹' {y}).encard : ℝ≥0∞) = Measure.count (P n ∩ F ⁻¹' {y}) := fun n =>
    (Measure.count_apply (hs n).measurableSet).symm
  simp_rw [← h1, h3]
  rw [iUnion_inter, ← Measure.count_apply (MeasurableSet.iUnion fun n => (hs n).measurableSet),
    measure_iUnion]
  · intro i j hij
    exact (hd hij).mono inter_subset_left inter_subset_left
  · exact fun n => (hs n).measurableSet

theorem area (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} {F' : E → E →L[ℝ] E}
    (hF : ∀ x, HasStrictFDerivAt F (F' x) x) (hc : Continuous F') {A : Set E}
    (hA : MeasurableSet A) :
    AEMeasurable (fun y => ((A ∩ F ⁻¹' {y}).encard : ℝ≥0∞)) μ ∧
    ∀ g : E → ℝ≥0∞, Measurable g → ∫⁻ x in A, ENNReal.ofReal |(F' x).det| * g (F x) ∂μ =
      ∫⁻ y, ((A ∩ F ⁻¹' {y}).encard : ℝ≥0∞) * g y ∂μ := by
  have hdet : Continuous fun x => (F' x).det := ContinuousLinearMap.continuous_det.comp hc
  set U : Set E := {x | (F' x).det ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun hdet continuous_const
  let S : Set (Set E) := insert ∅ {b ∈ countableBasis E | InjOn F b}
  have hS : S.Countable := ((countable_countableBasis E).mono (sep_subset _ _)).insert _
  obtain ⟨f, hf⟩ := hS.exists_eq_range (insert_nonempty _ _)
  have hfS : ∀ n, f n ∈ S := fun n => hf ▸ mem_range_self n
  have hfm : ∀ n, MeasurableSet (f n) := fun n => by
    rcases hfS n with h | h
    · rw [h]; exact MeasurableSet.empty
    · exact (isOpen_of_mem_countableBasis h.1).measurableSet
  have hfi : ∀ n, InjOn F (f n) := fun n => by
    rcases hfS n with h | h
    · rw [h]; exact injOn_empty F
    · exact h.2
  have hcov : U ⊆ ⋃ n, f n := by
    intro x hx
    obtain ⟨V, hV, hi⟩ := locInj hF hx
    obtain ⟨b, hb, hxb, hbV⟩ := (isBasis_countableBasis E).mem_nhds_iff.1 hV
    have : b ∈ S := Or.inr ⟨hb, hi.mono hbV⟩
    rw [hf] at this
    obtain ⟨n, rfl⟩ := this
    exact mem_iUnion_of_mem n hxb
  let P : ℕ → Set E := fun n => (A ∩ U) ∩ disjointed f n
  have hPm : ∀ n, MeasurableSet (P n) := fun n =>
    (hA.inter hUo.measurableSet).inter (MeasurableSet.disjointed hfm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun i j hij =>
    (disjoint_disjointed f hij).mono inter_subset_right inter_subset_right
  have hPi : ∀ n, InjOn F (P n) := fun n =>
    (hfi n).mono (inter_subset_right.trans (disjointed_subset f n))
  have hPU : ⋃ n, P n = A ∩ U := by
    rw [← inter_iUnion, iUnion_disjointed]
    exact inter_eq_left.2 (inter_subset_right.trans hcov)
  have hnull : μ (F '' Uᶜ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (hF x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => by simpa [hU] using hx)
  have hE : ∀ᵐ y ∂μ, ((A ∩ F ⁻¹' {y}).encard : ℝ≥0∞) = ∑' n, (F '' P n).indicator 1 y := by
    have : ∀ᵐ y ∂μ, y ∉ F '' Uᶜ := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [this] with y hy
    rw [← encard_eq_tsum hPd hPi, hPU]
    congr 2
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      by_contra h
      exact hy ⟨z, h, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have him : ∀ n, MeasurableSet (F '' P n) := fun n =>
    measurable_image_of_fderivWithin (hPm n)
      (fun x _ => (hF x).hasFDerivAt.hasFDerivWithinAt) (hPi n)
  have hmI : ∀ n, Measurable ((F '' P n).indicator (1 : E → ℝ≥0∞)) := fun n =>
    measurable_one.indicator (him n)
  refine ⟨⟨_, Measurable.tsum hmI, hE⟩, fun g hg => ?_⟩
  have h2 : ∫⁻ y, ((A ∩ F ⁻¹' {y}).encard : ℝ≥0∞) * g y ∂μ =
      ∫⁻ y, ∑' n, (F '' P n).indicator 1 y * g y ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hE] with y hy
    rw [hy, ENNReal.tsum_mul_right]
  rw [h2, lintegral_tsum (f := fun n y => (F '' P n).indicator 1 y * g y)
    fun n => ((hmI n).mul hg).aemeasurable]
  have h3 : ∀ n, ∫⁻ y, (F '' P n).indicator 1 y * g y ∂μ =
      ∫⁻ x in P n, ENNReal.ofReal |(F' x).det| * g (F x) ∂μ := by
    intro n
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hPm n)
      (fun x _ => (hF x).hasFDerivAt.hasFDerivWithinAt) (hPi n), ← lintegral_indicator (him n)]
    congr 1; ext y
    by_cases hy : y ∈ F '' P n <;> simp [hy]
  simp_rw [h3]
  rw [← lintegral_iUnion hPm hPd, hPU]
  rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter hUo.measurableSet)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · by_cases hu : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ A ∩ U from ⟨hx, hu⟩)]
    · have : (F' x).det = 0 := by
        by_contra h; exact hu h
      rw [indicator_of_mem hx, indicator_of_notMem fun h : x ∈ A ∩ U => hu h.2]
      simp [this]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h : x ∈ A ∩ U => hx h.1]

end DHEQ
