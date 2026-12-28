import DHEQ.Row
import DHEQ.GammaInt

/-! The constant `(2π)^{-N/2} E|det G₀| = Γ(n/2) π^{-n/2}`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace DHEQ

/-- `Γ(n/2) π^{-n/2}`, `n = N + 1`. -/
noncomputable def kap (N : ℕ) : ℝ :=
  Real.Gamma (((N : ℝ) + 1) / 2) * Real.pi ^ (-(((N : ℝ) + 1) / 2))

theorem kap_pos (N : ℕ) : 0 < kap N := by
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((N : ℝ) + 1) / 2 by positivity)
  unfold kap; positivity

theorem inner_one {N : ℕ} {G : Fin N → Fin N → ℝ} (h : (of G : Matrix (Fin N) (Fin N) ℝ).det ≠ 0) :
    ∫⁻ t : Fin N → ℝ, (∏ i, gaussianPDF 0 1 (G i ⬝ᵥ t)) *
      ENNReal.ofReal |(of G * 1 : Matrix (Fin N) (Fin N) ℝ).det| = 1 := by
  have hp : Measurable fun x : Fin N → ℝ => ∏ i, gaussianPDF 0 1 (x i) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have hG : Measurable fun t : Fin N → ℝ => (of G : Matrix (Fin N) (Fin N) ℝ) *ᵥ t :=
    (mv (of G)).continuous.measurable
  have h2 := lintegral_map (μ := (volume : Measure (Fin N → ℝ))) hp hG
  rw [show (fun t : Fin N → ℝ => (of G : Matrix (Fin N) (Fin N) ℝ) *ᵥ t) =
    toLin' (of G : Matrix (Fin N) (Fin N) ℝ) from by ext; simp,
    Real.map_matrix_volume_pi_eq_smul_volume_pi h, lintegral_smul_measure] at h2
  have h3 := lint_pi (ι := Fin N) (volume : Measure ℝ) (fun _ => gaussianPDF 0 1)
    fun _ => measurable_gaussianPDF 0 1
  rw [← volume_pi] at h3
  simp only [lintegral_gaussianPDF_eq_one 0 one_ne_zero, Finset.prod_const_one] at h3
  rw [h3] at h2
  rw [lintegral_mul_const _ (by
    exact hp.comp hG)]
  have h4 : ∫⁻ t : Fin N → ℝ, ∏ i, gaussianPDF 0 1 (G i ⬝ᵥ t) =
      ENNReal.ofReal |(of G : Matrix (Fin N) (Fin N) ℝ).det⁻¹| := by
    simpa [mulVec] using h2.symm
  rw [h4, Matrix.mul_one, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ h]
  simp

theorem eDet_val (N : ℕ) : ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ N) * eDet (Fin N) =
    ENNReal.ofReal (kap N) := by
  have hm : Measurable fun p : (Fin N → ℝ) × (Fin N → Fin N → ℝ) =>
      (∏ i, gaussianPDF 0 1 (p.2 i ⬝ᵥ p.1)) *
      ENNReal.ofReal |(of p.2 * 1 : Matrix (Fin N) (Fin N) ℝ).det| := by
    refine Measurable.mul (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDF 0 1).comp ?_) (meas_absdet fun i j => ?_)
    · simp only [dotProduct]; fun_prop
    · simp only [Matrix.mul_one, of_apply]; fun_prop
  have h1 : ∫⁻ t : Fin N → ℝ, ∫⁻ G, (∏ i, gaussianPDF 0 1 (G i ⬝ᵥ t)) *
      ENNReal.ofReal |(of G * 1 : Matrix (Fin N) (Fin N) ℝ).det| ∂gam2 (Fin N) (Fin N) = 1 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    rw [lintegral_congr_ae (g := fun _ => 1) (by
      filter_upwards [ae_det (κ := Fin N)] with G hG
      exact inner_one hG)]
    simp
  simp_rw [jac] at h1
  have h2 : ∀ t : Fin N → ℝ, ((√(2 * Real.pi))⁻¹ / qv t) ^ Fintype.card (Fin N) *
      √((1 : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Rm t * Rm t) * 1).det =
      (√(2 * Real.pi))⁻¹ ^ N * (1 + ∑ i, t i ^ 2) ^ (-(((N : ℝ) + 1) / 2)) := by
    intro t
    have hq := qv_pos t
    have hs : 1 + ∑ i, t i ^ 2 = qv t ^ 2 := by rw [qv_sq]; simp [dotProduct, sq]
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, det_mul, det_Rm,
      Real.sqrt_mul_self (by positivity), Fintype.card_fin, hs, ← Real.rpow_natCast (qv t) 2,
      ← Real.rpow_mul hq.le, show ((2 : ℕ) : ℝ) * -(((N : ℝ) + 1) / 2) = -((N + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_neg hq.le, Real.rpow_natCast, div_pow, pow_succ (qv t)]
    generalize (√(2 * Real.pi))⁻¹ = s
    field_simp
  simp_rw [h2]at h1
  have hc : (0 : ℝ) ≤ (√(2 * Real.pi))⁻¹ ^ N := by positivity
  simp_rw [ENNReal.ofReal_mul hc] at h1
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), cauchy_int,
    mul_right_comm] at h1
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((N : ℝ) + 1) / 2 by positivity)
  have hp := Real.pi_pos
  rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [inv_div, kap, Real.rpow_neg hp.le]; rfl

end DHEQ
