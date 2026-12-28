import DHEQ.KacA
import DHEQ.CubeBd
import DHEQ.GammaInt

/-! Changes of variables: `t = e^{z/2}` and the frequencies `x(z)`. -/

open MeasureTheory Matrix
open scoped ENNReal

namespace DHEQ

variable {N : ℕ}

noncomputable def lg (t : Fin N → ℝ) : Fin N → ℝ := fun i => 2 * Real.log (t i)

theorem ex_mem (z : Fin N → ℝ) : ex z ∈ orth N := fun _ => Real.exp_pos _
theorem ex_lg {t : Fin N → ℝ} (ht : t ∈ orth N) : ex (lg t) = t := by
  funext i; simp only [ex, lg]
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (ht i)]
theorem lg_ex (z : Fin N → ℝ) : lg (ex z) = z := by
  funext i; simp only [ex, lg, Real.log_exp]; ring
theorem ex_cont : Continuous (ex (N := N)) :=
  continuous_pi fun i => ((continuous_apply i).div_const 2).rexp
theorem orth_open : IsOpen (orth N) := by
  have : orth N = ⋂ i, {t | 0 < t i} := by ext; simp [orth]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
theorem lg_cont : ContinuousOn (lg (N := N)) (orth N) :=
  continuousOn_pi.2 fun i => continuousOn_const.mul
    ((continuous_apply i).continuousOn.log fun t ht => (ht i).ne')

theorem ex_image {B : Set (Fin N → ℝ)} (hB : B ⊆ orth N) : ex '' (ex ⁻¹' B) = B := by
  refine Set.image_preimage_eq_of_subset fun t ht => ⟨lg t, ex_lg (hB ht)⟩

theorem ex_deriv (z : Fin N → ℝ) :
    HasFDerivAt ex (LinearMap.toContinuousLinearMap
      (diagonal fun i => ex z i / 2 : Matrix (Fin N) (Fin N) ℝ).mulVecLin) z := by
  rw [hasFDerivAt_pi']
  intro i
  refine (((hasFDerivAt_apply (𝕜 := ℝ) i z).mul_const (2 : ℝ)⁻¹).exp).congr_fderiv ?_
  ext y
  simp [mulVec_diagonal, ex, div_eq_mul_inv]
  try ring

theorem ex_lint {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) (hBo : B ⊆ orth N)
    (φ : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ z in ex ⁻¹' B, φ z = ∫⁻ t in B, ENNReal.ofReal (2 ^ N / ∏ i, t i) * φ (lg t) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ex_cont.measurable hB)
    (fun z _ => (ex_deriv z).hasFDerivWithinAt)
    (Function.LeftInverse.injective lg_ex).injOn
    (fun t => ENNReal.ofReal (2 ^ N / ∏ i, t i) * φ (lg t))
  rw [ex_image hBo] at h
  rw [h]
  refine lintegral_congr fun z => ?_
  have hd : (LinearMap.toContinuousLinearMap
      (diagonal fun i => ex z i / 2 : Matrix (Fin N) (Fin N) ℝ).mulVecLin).det =
      (∏ i, ex z i) / 2 ^ N := by
    change LinearMap.det (diagonal fun i => ex z i / 2 : Matrix (Fin N) (Fin N) ℝ).mulVecLin = _
    rw [← toLin'_apply', LinearMap.det_toLin', det_diagonal, Finset.prod_div_distrib]
    simp
  have hP : 0 < ∏ i, ex z i := Finset.prod_pos fun i _ => ex_mem z i
  rw [hd, lg_ex, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  rw [show (∏ i, ex z i) / 2 ^ N * (2 ^ N / ∏ i, ex z i) = 1 by field_simp]
  simp

theorem TT_lg {t : Fin N → ℝ} (ht : t ∈ orth N) : TT (lg t) = 1 + ∑ i, t i := by
  rw [TT, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp [zz]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zz, Fin.snoc_castSucc]; exact congrFun (ex_lg ht) i

theorem DD'_lg {t : Fin N → ℝ} (ht : t ∈ orth N) :
    √(DD' (lg t)) / ∏ i, t i =
      (∏ i, t i) ^ (-(1 / 2) : ℝ) * (1 + ∑ i, t i) ^ (-(((N : ℝ) + 1) / 2)) := by
  have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hS : 0 < 1 + ∑ i, t i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht i).le
    linarith
  have h1 : DD' (lg t) = (∏ i, t i) * ((1 + ∑ i, t i) ^ (N + 1))⁻¹ := by
    simp only [DD', xz, TT_lg ht]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_castSucc, div_eq_mul_inv]
    congr 1
    have : ∀ i : Fin N, Real.exp (zz (lg t) i.castSucc / 2) = t i := fun i => by
      simp only [zz, Fin.snoc_castSucc]; exact congrFun (ex_lg ht) i
    simp only [this]
    simp [zz]
  rw [h1, Real.sqrt_mul hP.le, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hS.le, ← Real.rpow_neg hS.le]
  have h2 : (∏ i, t i) ^ (-(1 / 2) : ℝ) = (∏ i, t i) ^ (1 / 2 : ℝ) / ∏ i, t i := by
    rw [eq_div_iff hP.ne']
    nth_rewrite 2 [← Real.rpow_one (∏ i, t i)]
    rw [← Real.rpow_add hP]; norm_num
  rw [h2, show -(((N + 1 : ℕ) : ℝ) * (1 / 2)) = -(((N : ℝ) + 1) / 2) by push_cast; ring]
  ring

/-- `∫ √(x₁…x_n) dz = 2^N / κ_N`. -/
theorem int_DD' (N : ℕ) : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal √(DD' z) =
    ENNReal.ofReal (2 ^ N / kap N) := by
  have h := ex_lint (N := N) orth_open.measurableSet subset_rfl fun z => ENNReal.ofReal √(DD' z)
  rw [show ex ⁻¹' orth N = Set.univ from Set.eq_univ_of_forall ex_mem, setLIntegral_univ] at h
  have h2 : ∫⁻ t in orth N, ENNReal.ofReal (2 ^ N / ∏ i, t i) * ENNReal.ofReal √(DD' (lg t)) =
      ∫⁻ t in orth N, ENNReal.ofReal (2 ^ N) * ENNReal.ofReal
        ((∏ i, t i) ^ (-(1 / 2) : ℝ) * (1 + ∑ i, t i) ^ (-(((N : ℝ) + 1) / 2))) := by
    refine setLIntegral_congr_fun orth_open.measurableSet fun t ht => ?_
    have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
    rw [← DD'_lg ht, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [h, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h3 := dirichlet_int N
  change ENNReal.ofReal (2 ^ N) * ∫⁻ t in {t : Fin N → ℝ | ∀ i, 0 < t i}, _ = _
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hG : 0 < Real.Gamma (((N : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi := Real.rpow_pos_of_pos Real.pi_pos (((N : ℝ) + 1) / 2)
  rw [kap, Real.rpow_neg Real.pi_pos.le]
  field_simp

end DHEQ
