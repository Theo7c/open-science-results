import DHEQ.Gauss

/-! The Gaussian substitution `ξ = R η`, `R = 1 - c v vᵀ`, `R² = (1 + v vᵀ)⁻¹`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace DHEQ
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem det_one_sub_vec (c : ℝ) (v : ι → ℝ) :
    (1 - c • vecMulVec v v : Matrix ι ι ℝ).det = 1 - c * v ⬝ᵥ v := by
  have h : (c • vecMulVec v v : Matrix ι ι ℝ) =
      replicateCol Unit (c • v) * replicateRow Unit v := by
    ext i j; simp [vecMulVec, mul_apply, mul_assoc]
  rw [h, det_one_sub_mul_comm, det_unique]
  simp [mul_apply, dotProduct, Finset.mul_sum, mul_left_comm]

/-- `√(1 + |v|²)`. -/
noncomputable def qv (v : ι → ℝ) : ℝ := √(1 + v ⬝ᵥ v)

theorem dot_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
theorem qv_pos (v : ι → ℝ) : 0 < qv v := Real.sqrt_pos.2 (by linarith [dot_nonneg v])
theorem qv_sq (v : ι → ℝ) : qv v ^ 2 = 1 + v ⬝ᵥ v := Real.sq_sqrt (by linarith [dot_nonneg v])

noncomputable def cv (v : ι → ℝ) : ℝ := 1 / (qv v * (qv v + 1))

noncomputable def Rm (v : ι → ℝ) : Matrix ι ι ℝ := 1 - cv v • vecMulVec v v

theorem cv_dot (v : ι → ℝ) : 1 - cv v * v ⬝ᵥ v = 1 / qv v := by
  have h := qv_pos v
  have h2 : v ⬝ᵥ v = qv v ^ 2 - 1 := by rw [qv_sq]; ring
  rw [h2, cv]; field_simp; ring

theorem cv_two (v : ι → ℝ) : 2 * cv v - cv v ^ 2 * v ⬝ᵥ v = 1 / qv v ^ 2 := by
  have h := qv_pos v
  have h2 : v ⬝ᵥ v = qv v ^ 2 - 1 := by rw [qv_sq]; ring
  rw [h2, cv]; field_simp; ring

theorem det_Rm (v : ι → ℝ) : (Rm v).det = 1 / qv v := by rw [Rm, det_one_sub_vec, cv_dot]

theorem Rm_transpose (v : ι → ℝ) : (Rm v)ᵀ = Rm v := by
  ext i j; simp [Rm, vecMulVec, one_apply, eq_comm, mul_comm]

theorem Rm_sq (v : ι → ℝ) : Rm v * Rm v = 1 - (1 / qv v ^ 2) • vecMulVec v v := by
  have h : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    ext i j
    simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← cv_two, Rm, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, h]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem Rm_mulVec (v x : ι → ℝ) : Rm v *ᵥ x = x - (cv v * v ⬝ᵥ x) • v := by
  have h : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Rm, sub_mulVec, one_mulVec, smul_mulVec, h, smul_smul]

theorem Rm_energy (v x : ι → ℝ) :
    (Rm v *ᵥ x) ⬝ᵥ (Rm v *ᵥ x) + ((Rm v *ᵥ x) ⬝ᵥ v) ^ 2 = x ⬝ᵥ x := by
  have h1 := cv_two v
  have h2 := cv_dot v
  have h3 : (1 - cv v * v ⬝ᵥ v) ^ 2 = 1 / qv v ^ 2 := by rw [h2]; ring
  rw [Rm_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x v]
  linear_combination (v ⬝ᵥ x) ^ 2 * (h3 - h1)

/-- The normalised weight of one row. -/
noncomputable def wt (v ξ : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (qv v * Real.exp (-(ξ ⬝ᵥ v) ^ 2 / 2))

theorem cont_dot (v : ι → ℝ) : Continuous fun ξ : ι → ℝ => ξ ⬝ᵥ v := by
  simp only [dotProduct]; fun_prop

theorem wt_meas (v : ι → ℝ) : Measurable (wt v) := by
  have := (cont_dot v).measurable
  unfold wt; fun_prop

theorem pdf_prod (x : ι → ℝ) : ∏ i, gaussianPDF 0 1 (x i) =
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2)) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp [dotProduct, sq]

theorem row_law (v : ι → ℝ) :
    (gam ι).map (fun η => Rm v *ᵥ η) = (gam ι).withDensity (wt v) := by
  have hR : Measurable fun η : ι → ℝ => Rm v *ᵥ η := (mv (Rm v)).continuous.measurable
  have hq := qv_pos v
  have hdet : (Rm v).det ≠ 0 := by rw [det_Rm]; positivity
  have hp : Measurable fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  let c : ℝ := (√(2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hc : 0 ≤ c := by positivity
  let G : (ι → ℝ) → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (c * Real.exp (-(ξ ⬝ᵥ ξ + (ξ ⬝ᵥ v) ^ 2) / 2))
  have hG : Measurable G := by
    have h1 := (cont_dot v).measurable
    have h2 : Measurable fun ξ : ι → ℝ => ξ ⬝ᵥ ξ := by simp only [dotProduct]; fun_prop
    simp only [G]; fun_prop
  ext s hs
  rw [Measure.map_apply hR hs, withDensity_apply _ hs, gam_dens,
    withDensity_apply _ (hR hs), ← lintegral_indicator (hR hs), ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul _ hp ((wt_meas v).indicator hs)]
  have h1 : ∀ x, (((fun η => Rm v *ᵥ η) ⁻¹' s).indicator
      (fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i))) x = (s.indicator G) (Rm v *ᵥ x) := by
    intro x
    by_cases h : Rm v *ᵥ x ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ _ from h), pdf_prod]
      simp only [G]; rw [Rm_energy]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ _ from h)]
  simp_rw [h1]
  have hv := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have h2 := lintegral_map (μ := (volume : Measure (ι → ℝ))) (hG.indicator hs) hR
  rw [← h2, show (fun η : ι → ℝ => Rm v *ᵥ η) = toLin' (Rm v) from by ext; simp, hv,
    lintegral_smul_measure, det_Rm, smul_eq_mul, ← lintegral_const_mul _ (hG.indicator hs)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ s
  · simp only [Pi.mul_apply, Set.indicator_of_mem h]
    rw [pdf_prod, wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div, inv_inv, abs_of_pos hq,
      show -(x ⬝ᵥ x + (x ⬝ᵥ v) ^ 2) / 2 = -(x ⬝ᵥ x) / 2 + -(x ⬝ᵥ v) ^ 2 / 2 by ring, Real.exp_add]
    simp only [c]; ring
  · simp [Set.indicator_of_notMem h]

/-- All rows at once. -/
theorem rows_law (v : ι → ℝ) :
    (gam2 κ ι).map (fun G i => Rm v *ᵥ G i) =
      (gam2 κ ι).withDensity fun G => ∏ i, wt v (G i) := by
  have hR : Measurable fun η : ι → ℝ => Rm v *ᵥ η := (mv (Rm v)).continuous.measurable
  have i1 : IsProbabilityMeasure ((gam ι).map fun η => Rm v *ᵥ η) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((gam ι).withDensity (wt v)) := by rw [← row_law]; exact i1
  rw [Measure.pi_map_pi fun _ => hR.aemeasurable, row_law]
  exact pi_dens (gam ι) _ (wt_meas v)

/-- `E |det G₀|` for a square standard Gaussian matrix. -/
noncomputable def eDet (κ : Type*) [Fintype κ] [DecidableEq κ] : ℝ≥0∞ :=
  ∫⁻ H, ENNReal.ofReal |(of H : Matrix κ κ ℝ).det| ∂gam2 κ κ

theorem meas_absdet {X : Type*} [MeasurableSpace X] {f : X → Matrix κ κ ℝ}
    (hf : ∀ i j, Measurable fun x => f x i j) :
    Measurable fun x => ENNReal.ofReal |(f x).det| := by
  have : Measurable fun x => (f x).det := by
    simp only [det_apply]
    exact Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun i _ => hf _ _).const_smul _
  exact this.abs.ennreal_ofReal

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_gram {P : Matrix κ κ ℝ} (h : P.PosSemidef) : ∃ Y : Matrix κ κ ℝ, P = Yᴴ * Y :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg

theorem eDet_aux (B : Matrix ι κ ℝ) :
    ∫⁻ G, ENNReal.ofReal |(of G * B : Matrix κ κ ℝ).det| ∂gam2 κ ι =
      ∫⁻ M, ENNReal.ofReal |(of M : Matrix κ κ ℝ).det|
        ∂(gam2 κ ι).map (fun G i => Bᵀ *ᵥ G i) := by
  rw [lintegral_map (meas_absdet fun i j => by simp only [of_apply]; fun_prop)]
  · refine lintegral_congr fun G => ?_
    congr 3
    ext i j; simp [mul_apply, mulVec, dotProduct, mul_comm]
  · exact measurable_pi_iff.2 fun i =>
      ((mv Bᵀ).continuous.measurable).comp (measurable_pi_apply i)

theorem eDet_mul (A : Matrix ι κ ℝ) :
    ∫⁻ G, ENNReal.ofReal |(of G * A : Matrix κ κ ℝ).det| ∂gam2 κ ι =
      ENNReal.ofReal √(Aᵀ * A).det * eDet κ := by
  obtain ⟨S, hS⟩ := exists_gram
    (by simpa using posSemidef_conjTranspose_mul_self A)
  rw [conjTranspose_eq_transpose_of_trivial] at hS
  rw [eDet_aux, law_right A S hS, ← eDet_aux, hS, det_mul, det_transpose, Real.sqrt_mul_self_eq_abs,
    eDet, ← lintegral_const_mul _ (meas_absdet fun i j => by simp only [of_apply]; fun_prop)]
  refine lintegral_congr fun G => ?_
  rw [det_mul, abs_mul, mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]

theorem pdf_wt (v ξ : ι → ℝ) : gaussianPDF 0 1 (ξ ⬝ᵥ v) =
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ / qv v) * wt v ξ := by
  have hq := qv_pos v
  rw [gaussianPDF, wt, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  field_simp

/-- The Gaussian matrix integral in the zero-counting formula. -/
theorem jac (v : ι → ℝ) (W : Matrix ι κ ℝ) :
    ∫⁻ G, (∏ i, gaussianPDF 0 1 (G i ⬝ᵥ v)) *
      ENNReal.ofReal |(of G * W : Matrix κ κ ℝ).det| ∂gam2 κ ι =
    ENNReal.ofReal (((√(2 * Real.pi))⁻¹ / qv v) ^ Fintype.card κ *
      √(Wᵀ * (Rm v * Rm v) * W).det) * eDet κ := by
  have hq := qv_pos v
  have hd : Measurable fun G : κ → ι → ℝ =>
      ENNReal.ofReal |(of G * W : Matrix κ κ ℝ).det| :=
    meas_absdet fun i j => by simp only [mul_apply, of_apply]; fun_prop
  have hw : Measurable fun G : κ → ι → ℝ => ∏ i, wt v (G i) :=
    Finset.measurable_prod _ fun i _ => (wt_meas v).comp (measurable_pi_apply i)
  have hR : Measurable fun (G : κ → ι → ℝ) i => Rm v *ᵥ G i := measurable_pi_iff.2 fun i =>
      ((mv (Rm v)).continuous.measurable).comp (measurable_pi_apply i)
  simp_rw [pdf_wt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  rw [lintegral_const_mul _ (f := fun G : κ → ι → ℝ => (∏ i, wt v (G i)) *
    ENNReal.ofReal |(of G * W : Matrix κ κ ℝ).det|) (hw.mul hd)]
  have h1 := lintegral_withDensity_eq_lintegral_mul (gam2 κ ι) hw hd
  simp only [Pi.mul_apply] at h1
  rw [← h1, ← rows_law, lintegral_map hd hR]
  have h2 : ∀ G : κ → ι → ℝ, (of (fun i => Rm v *ᵥ G i) * W : Matrix κ κ ℝ) =
      of G * (Rm v * W) := by
    intro G
    rw [← Matrix.mul_assoc]; congr 1
    ext i j
    simp only [of_apply, mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← transpose_apply (Rm v), Rm_transpose]
  simp_rw [h2]
  rw [eDet_mul, transpose_mul, Rm_transpose, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), mul_assoc]
  simp only [Matrix.mul_assoc]

theorem gam2_dens : gam2 κ ι =
    volume.withDensity fun G : κ → ι → ℝ => ∏ i, ∏ j, gaussianPDF 0 1 (G i j) := by
  have hs : SigmaFinite ((volume : Measure (ι → ℝ)).withDensity
      fun x => ∏ i, gaussianPDF 0 1 (x i)) := by rw [← gam_dens]; infer_instance
  rw [gam2, gam_dens]
  exact pi_dens (volume : Measure (ι → ℝ)) _ (Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i))

/-- A square Gaussian matrix is almost surely invertible. -/
theorem ae_det : ∀ᵐ G ∂gam2 κ κ, (of G : Matrix κ κ ℝ).det ≠ 0 := by
  have hdm : Measurable fun G : κ → κ → ℝ => (of G : Matrix κ κ ℝ).det := by
    simp only [det_apply, of_apply]; fun_prop
  let Z : Set (κ → κ → ℝ) := {G | (of G : Matrix κ κ ℝ).det = 0}
  have hZ : MeasurableSet Z := hdm (measurableSet_singleton 0)
  let I : κ → κ → ℝ := fun i j => if i = j then 1 else 0
  have hfin : ∀ G : κ → κ → ℝ, volume {s : ℝ | G + s • I ∈ Z} = 0 := by
    intro G
    refine Set.Finite.measure_zero ?_ _
    refine ((-of G : Matrix κ κ ℝ).charpoly.roots.toFinset.finite_toSet).subset fun s hs => ?_
    have h1 : (of (G + s • I) : Matrix κ κ ℝ).det = 0 := hs
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← h1]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [I, h, scalar_apply, add_comm]
  have hvol : (volume : Measure (κ → κ → ℝ)) Z = 0 := by
    have hm : Measurable fun p : (κ → κ → ℝ) × ℝ => p.1 + p.2 • I := by fun_prop
    have h1 : ((volume : Measure (κ → κ → ℝ)).prod (volume : Measure ℝ))
        ((fun p => p.1 + p.2 • I) ⁻¹' Z) = 0 := by
      rw [Measure.prod_apply (hm hZ)]
      simp only [Set.preimage_preimage]
      exact (lintegral_congr fun G => hfin G).trans lintegral_zero
    rw [Measure.prod_apply_symm (hm hZ)] at h1
    have h2 : ∀ s : ℝ, (volume : Measure (κ → κ → ℝ))
        ((fun G => (G, s)) ⁻¹' ((fun p : (κ → κ → ℝ) × ℝ => p.1 + p.2 • I) ⁻¹' Z)) =
        volume Z := fun s => measure_preimage_add_right volume (s • I) Z
    simp_rw [h2] at h1
    simpa using h1
  have hac : gam2 κ κ ≪ volume := by
    rw [gam2_dens]; exact withDensity_absolutelyContinuous _ _
  exact measure_eq_zero_iff_ae_notMem.1 (hac hvol)

end DHEQ
