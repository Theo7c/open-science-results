import Mathlib

/-! Finite products of standard Gaussians: densities, laws of linear images. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace DHEQ

theorem lint_fin {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have hm : Measurable fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable hm.aemeasurable, lint_fin μ n _ fun i => hf i.succ]

theorem lint_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => μ) e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _), ← e.prod_comp, ← lint_fin μ _ _ fun i => hf (e i)]
  refine lintegral_congr fun x => ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply]

theorem pi_dens {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : X → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : ι => μ.withDensity f) =
      (Measure.pi fun _ : ι => μ).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ i, μ.withDensity f (s i) = ∫⁻ x, (s i).indicator f x ∂μ := fun i => by
    rw [withDensity_apply f (hs i), lintegral_indicator (hs i)]
  simp_rw [h1]
  rw [← lint_pi μ _ fun i => hf.indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) f).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)).symm

/-- Law of a standard Gaussian vector. -/
noncomputable abbrev gam (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Law of a matrix with independent standard Gaussian entries, stored by rows. -/
noncomputable abbrev gam2 (κ ι : Type*) [Fintype ι] [Fintype κ] : Measure (κ → ι → ℝ) :=
  Measure.pi fun _ => gam ι

theorem gam_dens (ι : Type*) [Fintype ι] :
    gam ι = volume.withDensity fun x => ∏ i, gaussianPDF 0 1 (x i) := by
  have h : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by rw [← h]; infer_instance
  rw [gam]
  simp_rw [h]
  exact pi_dens volume _ (measurable_gaussianPDF 0 1)

theorem cf_gauss (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  rw [charFunDual_eq_charFun_map_one, show (L : ℝ → ℝ) = fun x => L 1 * x by
    ext x; rw [mul_comm, ← smul_eq_mul, ← map_smul]; simp, gaussianReal_map_const_mul,
    charFun_gaussianReal]
  congr 1; push_cast; simp; ring

variable {ι ρ κ τ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq ρ] [DecidableEq κ] [DecidableEq τ]

theorem cf_gam (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (gam ι) L = Complex.exp (-((∑ i, L (Pi.single i 1) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_pi]
  simp_rw [cf_gauss]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rfl

theorem cf_gam2 (L : StrongDual ℝ (κ → ι → ℝ)) :
    charFunDual (gam2 κ ι) L =
      Complex.exp (-((∑ j, ∑ i, L (Pi.single j (Pi.single i 1)) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_pi]
  simp_rw [cf_gam]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem sq_sum_gram (A : Matrix κ ι ℝ) (l : κ → ℝ) :
    ∑ i, (∑ j, A j i * l j) ^ 2 = l ⬝ᵥ (A * Aᵀ) *ᵥ l := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec, transpose_apply, sq]

/-- `x ↦ A x` as a continuous linear map. -/
noncomputable def mv (A : Matrix κ ι ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem mv_apply (A : Matrix κ ι ℝ) (x : ι → ℝ) : mv A x = A *ᵥ x := rfl

theorem cf_mv (C : Matrix κ ι ℝ) (L : StrongDual ℝ (κ → ℝ)) :
    charFunDual ((gam ι).map (mv C)) L =
      Complex.exp (-(((fun j => L (Pi.single j 1)) ⬝ᵥ (C * Cᵀ) *ᵥ
        (fun j => L (Pi.single j 1)) : ℝ) : ℂ) / 2) := by
  rw [charFunDual_map, cf_gam, ← sq_sum_gram]
  congr 5
  ext i
  congr 1
  rw [ContinuousLinearMap.comp_apply, mv_apply]
  have : C *ᵥ Pi.single i 1 = ∑ j, C j i • (Pi.single j 1 : κ → ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]; simp

set_option linter.unusedSectionVars false
theorem law_vec (A : Matrix κ ι ℝ) (B : Matrix κ ρ ℝ) (h : A * Aᵀ = B * Bᵀ) :
    (gam ι).map (fun x => A *ᵥ x) = (gam ρ).map (fun x => B *ᵥ x) := by
  have i1 : IsProbabilityMeasure ((gam ι).map (mv A)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have i2 : IsProbabilityMeasure ((gam ρ).map (mv B)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : (gam ι).map (mv A) = (gam ρ).map (mv B) :=
    Measure.ext_of_charFunDual (by ext L; rw [cf_mv, cf_mv, h])
  exact this

/-- Right multiplication. -/
theorem law_right (A : Matrix ι κ ℝ) (B : Matrix ρ κ ℝ) (h : Aᵀ * A = Bᵀ * B) :
    (gam2 τ ι).map (fun G i => Aᵀ *ᵥ G i) = (gam2 τ ρ).map (fun G i => Bᵀ *ᵥ G i) := by
  have hA : Measurable fun x : ι → ℝ => Aᵀ *ᵥ x := (mv Aᵀ).continuous.measurable
  have hB : Measurable fun x : ρ → ℝ => Bᵀ *ᵥ x := (mv Bᵀ).continuous.measurable
  have i1 : IsProbabilityMeasure ((gam ι).map fun x => Aᵀ *ᵥ x) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((gam ρ).map fun x => Bᵀ *ᵥ x) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi fun _ => hA.aemeasurable, Measure.pi_map_pi fun _ => hB.aemeasurable,
    law_vec Aᵀ Bᵀ (by simpa using h)]

end DHEQ
