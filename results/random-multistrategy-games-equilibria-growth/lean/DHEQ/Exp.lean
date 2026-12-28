import Mathlib

/-! Exponential families `W_k(z) = c_k e^{a_k·z}`: mean map, covariance, injectivity (Step 2). -/

open MeasureTheory Matrix
open scoped ENNReal

namespace DHEQ

variable {N : ℕ} {ι : Type*} [Fintype ι] (a : ι → Fin N → ℝ) (c : ι → ℝ)

noncomputable def Wt (k : ι) (z : Fin N → ℝ) : ℝ := c k * Real.exp (a k ⬝ᵥ z)
noncomputable def Zf (z : Fin N → ℝ) : ℝ := ∑ k, Wt a c k z
/-- Mean. -/
noncomputable def mu (z : Fin N → ℝ) (i : Fin N) : ℝ := (∑ k, a k i * Wt a c k z) / Zf a c z
/-- Covariance matrix. -/
noncomputable def Cov (z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => (∑ k, a k i * a k j * Wt a c k z) / Zf a c z - mu a c z i * mu a c z j

variable {a c}

theorem Wt_pos (hc : ∀ k, 0 < c k) (k : ι) (z : Fin N → ℝ) : 0 < Wt a c k z :=
  mul_pos (hc k) (Real.exp_pos _)

theorem Zf_pos [Nonempty ι] (hc : ∀ k, 0 < c k) (z : Fin N → ℝ) : 0 < Zf a c z :=
  Finset.sum_pos (fun k _ => Wt_pos hc k z) Finset.univ_nonempty

/-- `x ↦ u · x`. -/
noncomputable def dotL (u : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ u)

@[simp] theorem dotL_apply (u x : Fin N → ℝ) : dotL u x = u ⬝ᵥ x := rfl

theorem Wt_deriv (k : ι) (z : Fin N → ℝ) : HasFDerivAt (Wt a c k) (Wt a c k z • dotL (a k)) z := by
  have h := ((dotL (a k)).hasFDerivAt (x := z)).exp.const_mul (c k)
  refine h.congr_fderiv ?_
  ext x; simp [Wt, mul_assoc]

theorem Wt_contDiff (k : ι) : ContDiff ℝ 1 (Wt a c k) :=
  contDiff_const.mul (dotL (a k)).contDiff.exp

theorem Wt_cont (k : ι) : Continuous (Wt a c k) := (Wt_contDiff k).continuous

theorem Zf_cont : Continuous (Zf a c) := continuous_finsetSum _ fun k _ => Wt_cont k

theorem mu_cont [Nonempty ι] (hc : ∀ k, 0 < c k) (i : Fin N) : Continuous fun z => mu a c z i :=
  (continuous_finsetSum _ fun k _ => (Wt_cont k).const_mul _).div Zf_cont fun z => (Zf_pos hc z).ne'

theorem Cov_cont [Nonempty ι] (hc : ∀ k, 0 < c k) : Continuous (Cov a c) := by
  refine continuous_matrix fun i j => ?_
  exact ((continuous_finsetSum _ fun k _ => (Wt_cont k).const_mul _).div Zf_cont
    fun z => (Zf_pos hc z).ne').sub ((mu_cont hc i).mul (mu_cont hc j))

theorem mu_deriv [Nonempty ι] (hc : ∀ k, 0 < c k) (z : Fin N → ℝ) :
    HasFDerivAt (mu a c) (LinearMap.toContinuousLinearMap (Cov a c z).mulVecLin) z := by
  have hZ := (Zf_pos (a := a) hc z).ne'
  rw [hasFDerivAt_pi']
  intro i
  have h1 : HasFDerivAt (fun z => ∑ k, a k i * Wt a c k z)
      (∑ k, a k i • (Wt a c k z • dotL (a k))) z :=
    HasFDerivAt.fun_sum fun k _ => (Wt_deriv k z).const_mul _
  have h2 : HasFDerivAt (Zf a c) (∑ k, Wt a c k z • dotL (a k)) z :=
    HasFDerivAt.fun_sum fun k _ => Wt_deriv k z
  have h3 := h1.mul ((hasDerivAt_inv hZ).comp_hasFDerivAt z h2)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [mu, div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, dotL_apply, smul_eq_mul,
      Function.comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    have e1 : ∀ f : ι → ℝ, ∑ k, f k * (a k ⬝ᵥ x) = ∑ j, (∑ k, f k * a k j) * x j := by
      intro f
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, a k i * (Wt a c k z * (a k ⬝ᵥ x)) =
        ∑ j, (∑ k, a k i * a k j * Wt a c k z) * x j := by
      rw [← Finset.sum_congr rfl fun k _ => mul_assoc _ _ _, e1]
      exact Finset.sum_congr rfl fun j _ => by
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2, e1]
    simp only [mulVec, dotProduct, Cov, of_apply, mu]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, Wt a c k z * a k j = ∑ k, a k j * Wt a c k z :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]
    field_simp
    ring

/-- The quadratic form of the covariance is a variance. -/
theorem Cov_quad [Nonempty ι] (hc : ∀ k, 0 < c k) (z u : Fin N → ℝ) :
    u ⬝ᵥ Cov a c z *ᵥ u = (∑ k, Wt a c k z * (a k ⬝ᵥ u - mu a c z ⬝ᵥ u) ^ 2) / Zf a c z := by
  have hZ := (Zf_pos (a := a) hc z).ne'
  have h1 : mu a c z ⬝ᵥ u = (∑ k, Wt a c k z * (a k ⬝ᵥ u)) / Zf a c z := by
    simp only [dotProduct, mu, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : u ⬝ᵥ Cov a c z *ᵥ u =
      (∑ k, Wt a c k z * (a k ⬝ᵥ u) ^ 2) / Zf a c z - (mu a c z ⬝ᵥ u) ^ 2 := by
    have e1 : ∀ k, Wt a c k z * (a k ⬝ᵥ u) ^ 2 =
        ∑ i, ∑ j, u i * (a k i * a k j * Wt a c k z) * u j := by
      intro k
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    rw [Finset.sum_comm, sq]
    conv_rhs => rw [dotProduct, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    simp only [dotProduct, mulVec, Cov, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h3 : ∑ k, Wt a c k z * (a k ⬝ᵥ u - mu a c z ⬝ᵥ u) ^ 2 =
      ∑ k, Wt a c k z * (a k ⬝ᵥ u) ^ 2 - 2 * (mu a c z ⬝ᵥ u) * ∑ k, Wt a c k z * (a k ⬝ᵥ u) +
      (mu a c z ⬝ᵥ u) ^ 2 * Zf a c z := by
    rw [Zf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h4 : ∑ k, Wt a c k z * (a k ⬝ᵥ u) = (mu a c z ⬝ᵥ u) * Zf a c z := by
    rw [h1]; field_simp
  rw [h2, h3, h4]; field_simp; ring

/-- The exponents lie in no hyperplane. -/
def Span (a : ι → Fin N → ℝ) : Prop := ∀ u : Fin N → ℝ, (∀ k l, a k ⬝ᵥ u = a l ⬝ᵥ u) → u = 0

theorem Cov_quad_pos [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) (z : Fin N → ℝ)
    {u : Fin N → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ Cov a c z *ᵥ u := by
  rw [Cov_quad hc]
  refine div_pos ?_ (Zf_pos hc z)
  by_contra hn
  have h0 := le_antisymm (not_lt.1 hn)
    (Finset.sum_nonneg fun k _ => mul_nonneg (Wt_pos hc k z).le (sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg
    fun k _ => mul_nonneg (Wt_pos hc k z).le (sq_nonneg _)] at h0
  have h1 : ∀ k, a k ⬝ᵥ u = mu a c z ⬝ᵥ u := fun k => by
    have := (mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_left (Wt_pos hc k z).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  exact hu (ha u fun k l => (h1 k).trans (h1 l).symm)

theorem Cov_posDef [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) (z : Fin N → ℝ) :
    (Cov a c z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · ext i j; simp [Cov, mul_comm, mul_left_comm]
  · simpa using Cov_quad_pos hc ha z hu

theorem Cov_det_pos [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) (z : Fin N → ℝ) :
    0 < (Cov a c z).det := (Cov_posDef hc ha z).det_pos

theorem mu_inj [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) :
    Function.Injective (mu a c) := by
  intro z z' h
  by_contra hne
  have hu : z' - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  let g : ℝ → ℝ := fun s => (z' - z) ⬝ᵥ mu a c (z + s • (z' - z))
  have hg : ∀ s, HasDerivAt g ((z' - z) ⬝ᵥ Cov a c (z + s • (z' - z)) *ᵥ (z' - z)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => z + s • (z' - z)) (z' - z) s := by
      simpa using ((hasDerivAt_id s).smul_const (z' - z)).const_add z
    have h2 := (mu_deriv (a := a) hc (z + s • (z' - z))).comp_hasDerivAt s h1
    exact (dotL (z' - z)).hasFDerivAt.comp_hasDerivAt s h2
  have hmono : StrictMono g := strictMono_of_deriv_pos fun s => by
    rw [(hg s).deriv]; exact Cov_quad_pos hc ha _ hu
  have := hmono (show (0 : ℝ) < 1 by norm_num)
  simp [g, h] at this

/-- Step 2: `∫_A det Cov = vol μ(A)`. -/
theorem int_det [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) {A : Set (Fin N → ℝ)}
    (hA : MeasurableSet A) :
    ∫⁻ z in A, ENNReal.ofReal (Cov a c z).det = volume (mu a c '' A) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
    (fun z _ => (mu_deriv hc z).hasFDerivWithinAt) ((mu_inj hc ha).injOn)]
  refine lintegral_congr fun z => ?_
  have : (LinearMap.toContinuousLinearMap (Cov a c z).mulVecLin).det = (Cov a c z).det := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap]
    exact LinearMap.det_toLin' _
  rw [this, abs_of_pos (Cov_det_pos hc ha z)]

/-- Cauchy-Schwarz on a set of measure one. -/
theorem int_sqrt_sq [Nonempty ι] (hc : ∀ k, 0 < c k) (ha : Span a) {A : Set (Fin N → ℝ)}
    (hA : MeasurableSet A) (h1 : volume A = 1) :
    (∫⁻ z in A, ENNReal.ofReal √(Cov a c z).det) ^ 2 ≤ volume (mu a c '' A) := by
  have hd : Continuous fun z => (Cov a c z).det := (Cov_cont hc).matrix_det
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) Real.HolderConjugate.two_two
    (f := fun z => ENNReal.ofReal √(Cov a c z).det) (g := fun _ => 1)
    (hd.measurable.sqrt.ennreal_ofReal.aemeasurable) (by fun_prop)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ, h1] at h
  have h2 : ∀ z, ENNReal.ofReal √(Cov a c z).det ^ (2 : ℝ) = ENNReal.ofReal (Cov a c z).det := by
    intro z
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (Cov_det_pos hc ha z).le]
  simp_rw [h2] at h
  rw [int_det hc ha hA] at h
  calc _ ≤ (volume (mu a c '' A) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' h 2
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end DHEQ
