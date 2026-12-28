import DHEQ.Area
import DHEQ.Kappa
import DHEQ.Exp

/-! The zero-counting formula (Step 0), proved by solving for the constant coefficient and changing
variables. No random-field theory and no cited Kac-Rice formula. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace DHEQ

/-- Determinant of a shear-type block map. -/
theorem det_shear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T : (V × W) →L[ℝ] (V × W)) (L : V →ₗ[ℝ] V)
    (h1 : ∀ x, T (x, 0) = (L x, 0)) (h2 : ∀ y, (T (0, y)).2 = y) :
    T.det = LinearMap.det L := by
  let b := Module.finBasis ℝ V
  let b' := Module.finBasis ℝ W
  have h : LinearMap.toMatrix (b.prod b') (b.prod b') (T : (V × W) →ₗ[ℝ] (V × W)) =
      fromBlocks (LinearMap.toMatrix b b L)
        (of fun i j => b.repr (T (0, b' j)).1 i) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [LinearMap.toMatrix_apply, h1]
    · simp [LinearMap.toMatrix_apply]
    · simp [LinearMap.toMatrix_apply, h1]
    · simp [LinearMap.toMatrix_apply, h2, one_apply, Finsupp.single_apply, eq_comm]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (b.prod b'), h, det_fromBlocks_zero₂₁,
    det_one, mul_one, LinearMap.det_toMatrix]

variable {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → Fin N → ℝ) (c : κ → ℝ)

/-- Features `√c_k e^{a_k·z/2}`. -/
noncomputable def ft (z : Fin N → ℝ) (k : κ) : ℝ := √(c k) * Real.exp (a k ⬝ᵥ z / 2)
/-- Their derivatives. -/
noncomputable def ftD (z : Fin N → ℝ) : Matrix κ (Fin N) ℝ := of fun k j => ft a c z k * a k j / 2

omit [DecidableEq κ] in
theorem ft_cd (k : κ) : ContDiff ℝ 1 fun z => ft a c z k :=
  contDiff_const.mul (((dotL (a k)).contDiff.div_const 2).exp)

omit [DecidableEq κ] in
theorem ft_deriv (k : κ) (z : Fin N → ℝ) :
    HasFDerivAt (fun z => ft a c z k) ((ft a c z k / 2) • dotL (a k)) z := by
  have h := (((dotL (a k)).hasFDerivAt (x := z)).mul_const (2⁻¹ : ℝ)).exp.const_mul (√(c k))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [ft, div_eq_mul_inv]
  · ext x; simp [ft, div_eq_mul_inv]; ring

/-- `(z, G) ↦ (-G v(z), G)`. -/
noncomputable def Phi (p : (Fin N → ℝ) × (Fin N → κ → ℝ)) : (Fin N → ℝ) × (Fin N → κ → ℝ) :=
  (fun i => -(p.2 i ⬝ᵥ ft a c p.1), p.2)

omit [DecidableEq κ] in
theorem Phi_cd : ContDiff ℝ 1 (Phi a c) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ContDiff.neg ?_) contDiff_snd
  simp only [dotProduct]
  refine ContDiff.sum fun k _ => ContDiff.mul ?_ ((ft_cd a c k).comp contDiff_fst)
  fun_prop

theorem Phi_det (p : (Fin N → ℝ) × (Fin N → κ → ℝ)) :
    |(fderiv ℝ (Phi a c) p).det| = |(of p.2 * ftD a c p.1 : Matrix (Fin N) (Fin N) ℝ).det| := by
  have hd : DifferentiableAt ℝ (Phi a c) p := (Phi_cd a c).differentiable one_ne_zero p
  have h1 : ∀ x : Fin N → ℝ, fderiv ℝ (Phi a c) p (x, 0) =
      ((-(of p.2 * ftD a c p.1 : Matrix (Fin N) (Fin N) ℝ)).mulVecLin x, 0) := by
    intro x
    have h2 : HasFDerivAt (fun z : Fin N → ℝ => Phi a c (z, p.2))
        ((fderiv ℝ (Phi a c) p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
      HasFDerivAt.comp (f := fun z : Fin N → ℝ => (z, p.2)) p.1 hd.hasFDerivAt
        (hasFDerivAt_prodMk_left p.1 p.2)
    have h3 : HasFDerivAt (fun z : Fin N → ℝ => Phi a c (z, p.2))
        ((LinearMap.toContinuousLinearMap
          (-(of p.2 * ftD a c p.1 : Matrix (Fin N) (Fin N) ℝ)).mulVecLin).prod 0) p.1 := by
      refine HasFDerivAt.prodMk (hasFDerivAt_pi'.2 fun i => ?_) (hasFDerivAt_const _ _)
      have h4 : HasFDerivAt (fun z : Fin N → ℝ => -(p.2 i ⬝ᵥ ft a c z))
          (-∑ k, p.2 i k • ((ft a c p.1 k / 2) • dotL (a k))) p.1 :=
        (HasFDerivAt.fun_sum fun k _ => (ft_deriv a c k p.1).const_mul (p.2 i k)).neg
      refine h4.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
      simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, dotL_apply,
        smul_eq_mul, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        mulVecLin_apply, ContinuousLinearMap.proj_apply, neg_mulVec, Pi.neg_apply, mulVec,
        dotProduct, mul_apply, of_apply, ftD, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have h5 := congrArg (fun T => T x) (h2.unique h3)
    simpa using h5
  have h2 : ∀ y : Fin N → κ → ℝ, (fderiv ℝ (Phi a c) p (0, y)).2 = y := by
    intro y
    have h3 : HasFDerivAt (fun q => (Phi a c q).2)
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (Phi a c) p)) p :=
      HasFDerivAt.comp (g := Prod.snd) p hasFDerivAt_snd hd.hasFDerivAt
    have h4 : HasFDerivAt (fun q => (Phi a c q).2)
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → κ → ℝ)) p := hasFDerivAt_snd
    exact congrArg (fun T => T (0, y)) (h3.unique h4)
  rw [det_shear _ _ h1 h2, show LinearMap.det (-(of p.2 * ftD a c p.1 :
    Matrix (Fin N) (Fin N) ℝ)).mulVecLin = _ from LinearMap.det_toLin' _, det_neg, abs_mul]
  simp

/-- Zeros of `b + G v(z)`. -/
def Zr (b : Fin N → ℝ) (G : Fin N → κ → ℝ) : Set (Fin N → ℝ) :=
  {z | ∀ i, b i + G i ⬝ᵥ ft a c z = 0}

theorem kac_split {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    AEMeasurable (fun p : (Fin N → ℝ) × (Fin N → κ → ℝ) => ((A ∩ Zr a c p.1 p.2).encard : ℝ≥0∞))
      ((gam (Fin N)).prod (gam2 (Fin N) κ)) ∧
    ∫⁻ p, ((A ∩ Zr a c p.1 p.2).encard : ℝ≥0∞) ∂(gam (Fin N)).prod (gam2 (Fin N) κ) =
      ∫⁻ z in A, ENNReal.ofReal (((√(2 * Real.pi))⁻¹ / qv (ft a c z)) ^ N *
        √((ftD a c z)ᵀ * (Rm (ft a c z) * Rm (ft a c z)) * ftD a c z).det) * eDet (Fin N) := by
  let μ : Measure ((Fin N → ℝ) × (Fin N → κ → ℝ)) := volume.prod volume
  have hH : μ.IsAddHaarMeasure := by
    have i1 : (volume : Measure (κ → ℝ)).IsAddHaarMeasure := inferInstance
    have i2 : (volume : Measure (Fin N → κ → ℝ)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure (κ → ℝ)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  let g1 : (Fin N → ℝ) → ℝ≥0∞ := fun b => ∏ i, gaussianPDF 0 1 (b i)
  let g2 : (Fin N → κ → ℝ) → ℝ≥0∞ := fun G => ∏ i, ∏ j, gaussianPDF 0 1 (G i j)
  have hpdf := measurable_gaussianPDF 0 1
  have hg1 : Measurable g1 := Finset.measurable_prod _ fun i _ => hpdf.comp (measurable_pi_apply i)
  have hg2 : Measurable g2 := Finset.measurable_prod _ fun i _ => Finset.measurable_prod _
    fun j _ => hpdf.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hs1 : SigmaFinite ((volume : Measure (Fin N → ℝ)).withDensity g1) := by
    rw [← gam_dens]; infer_instance
  have hs2 : SigmaFinite ((volume : Measure (Fin N → κ → ℝ)).withDensity g2) := by
    rw [← gam2_dens]; infer_instance
  have hlaw : (gam (Fin N)).prod (gam2 (Fin N) κ) = μ.withDensity fun p => g1 p.1 * g2 p.2 := by
    rw [gam_dens, gam2_dens]
    exact prod_withDensity hg1 hg2
  have hgm : Measurable fun p : (Fin N → ℝ) × (Fin N → κ → ℝ) => g1 p.1 * g2 p.2 :=
    (hg1.comp measurable_fst).mul (hg2.comp measurable_snd)
  have hcd := Phi_cd a c
  obtain ⟨hm, har⟩ := area μ (F := Phi a c) (F' := fderiv ℝ (Phi a c))
    (fun x => hcd.contDiffAt.hasStrictFDerivAt one_ne_zero)
    (hcd.continuous_fderiv one_ne_zero) (hA.prod MeasurableSet.univ)
  have hcount : ∀ p : (Fin N → ℝ) × (Fin N → κ → ℝ),
      ((A ×ˢ Set.univ) ∩ Phi a c ⁻¹' {p}).encard = (A ∩ Zr a c p.1 p.2).encard := by
    rintro ⟨b, G⟩
    have : (A ×ˢ Set.univ) ∩ Phi a c ⁻¹' {(b, G)} =
        (fun z : Fin N → ℝ => (z, G)) '' (A ∩ Zr a c b G) := by
      ext ⟨z, G'⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage,
        Set.mem_singleton_iff, Phi, Prod.mk.injEq, Set.mem_image, Zr, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨z, ⟨h1, fun i => by rw [← congrFun h2 i]; ring⟩, rfl, rfl⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨h1, funext fun i => by linarith [h2 i], rfl⟩
    rw [this]
    exact (Set.injOn_of_injective (fun x y h => (Prod.mk.inj h).1)).encard_image
  simp_rw [hcount] at hm har
  refine ⟨by rw [hlaw]; exact hm.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable hm]
  have h1 := har _ hgm
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (g1 _ * g2 _)]
  rw [← h1]
  simp_rw [Phi_det]
  have hft : ∀ k, Continuous fun z => ft a c z k := fun k => (ft_cd a c k).continuous
  have hF : Measurable fun p : (Fin N → ℝ) × (Fin N → κ → ℝ) =>
      ENNReal.ofReal |(of p.2 * ftD a c p.1 : Matrix (Fin N) (Fin N) ℝ).det| *
        (g1 (Phi a c p).1 * g2 (Phi a c p).2) := by
    refine Measurable.mul (meas_absdet fun i j => ?_) (hgm.comp (Phi_cd a c).continuous.measurable)
    simp only [mul_apply, of_apply, ftD]
    refine Continuous.measurable (continuous_finsetSum _ fun k _ => ?_)
    have := (hft k).comp (continuous_fst (X := Fin N → ℝ) (Y := Fin N → κ → ℝ))
    simp only [Function.comp_def] at this
    fun_prop
  have hr : μ.restrict (A ×ˢ Set.univ) = (volume.restrict A).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hr, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun z => ?_
  have h2 := jac (κ := Fin N) (ft a c z) (ftD a c z)
  rw [Fintype.card_fin] at h2
  rw [← h2, gam2_dens, lintegral_withDensity_eq_lintegral_mul₀ hg2.aemeasurable]
  · refine lintegral_congr fun G => ?_
    have e : g1 (Phi a c (z, G)).1 = ∏ i, gaussianPDF 0 1 (G i ⬝ᵥ ft a c z) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Phi, gaussianPDF, gaussianPDFReal, sub_zero, neg_sq]
    rw [e]
    simp only [Pi.mul_apply, Phi]
    ring
  · refine (Measurable.mul (Finset.measurable_prod _ fun i _ => hpdf.comp ?_)
      (meas_absdet fun i j => ?_)).aemeasurable
    · simp only [dotProduct]; fun_prop
    · simp only [mul_apply, of_apply]; fun_prop

end DHEQ
