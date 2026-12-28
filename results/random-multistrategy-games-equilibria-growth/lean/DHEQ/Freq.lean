import DHEQ.Var
import DHEQ.LimCov

/-! The frequencies `z ↦ (x₁(z), …, x_N(z))` as a change of variables onto the open simplex. -/

open MeasureTheory Matrix
open scoped ENNReal

namespace DHEQ

variable {N : ℕ}

/-- Exponents `e_i / 2`, and `0` for the last strategy. -/
noncomputable def af (k : Fin (N + 1)) : Fin N → ℝ := fun i => if i.castSucc = k then 1 / 2 else 0

theorem af_dot (k : Fin (N + 1)) (z : Fin N → ℝ) : af k ⬝ᵥ z = zz z k / 2 := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [af, dotProduct, zz, (Fin.castSucc_lt_last _).ne]
  · simp [af, dotProduct, zz, Fin.castSucc_inj]; try ring

theorem af_Wt (k : Fin (N + 1)) (z : Fin N → ℝ) : Wt af (fun _ => 1) k z = Real.exp (zz z k / 2) := by
  rw [Wt, af_dot, one_mul]
theorem af_Zf (z : Fin N → ℝ) : Zf (af (N := N)) (fun _ => 1) z = TT z := by
  simp only [Zf, af_Wt, TT]

theorem af_mu (z : Fin N → ℝ) (i : Fin N) :
    mu (af (N := N)) (fun _ => 1) z i = (1 / 2) * xz z i.castSucc := by
  rw [mu, af_Zf, xz]
  simp only [af_Wt, af, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem af_Cov (z : Fin N → ℝ) : Cov (af (N := N)) (fun _ => 1) z =
    (1 / 4 : ℝ) • of fun i j => xz z i.castSucc * ((if i = j then 1 else 0) - xz z j.castSucc) := by
  ext i j
  rw [Cov, of_apply, af_mu, af_mu, af_Zf, Matrix.smul_apply, of_apply, smul_eq_mul]
  have : ∑ k, af k i * af k j * Wt (af (N := N)) (fun _ => 1) k z =
      (1 / 4) * (if i = j then Real.exp (zz z i.castSucc / 2) else 0) := by
    simp only [af_Wt, af, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Fin.castSucc_inj]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  rw [this]
  by_cases h : i = j
  · subst h; simp only [if_true, xz]; ring
  · simp only [h, if_false]; ring

theorem af_span : Span (af (N := N)) := by
  intro u hu
  funext i
  have h := hu i.castSucc (Fin.last N)
  rw [af_dot, af_dot] at h
  simp only [zz, Fin.snoc_castSucc, Fin.snoc_last] at h
  simp only [Pi.zero_apply]; linarith

theorem af_det (z : Fin N → ℝ) :
    ((2 : ℝ) • Cov (af (N := N)) (fun _ => 1) z).det = DD' z / 2 ^ N := by
  have e2 : 1 - ∑ i : Fin N, xz z i.castSucc = xz z (Fin.last N) := by linarith [xz_sum' z]
  rw [af_Cov, smul_smul, det_smul, det_simplex (fun i : Fin N => xz z i.castSucc), e2,
    ← Fin.prod_univ_castSucc (fun j => xz z j), Fintype.card_fin, DD']
  rw [show (2 * (1 / 4) : ℝ) = 2⁻¹ by norm_num, inv_pow, inv_mul_eq_div]

/-- First `N` frequencies. -/
noncomputable def fr (z : Fin N → ℝ) : Fin N → ℝ := fun i => xz z i.castSucc

theorem fr_eq : fr (N := N) = fun z => (2 : ℝ) • mu (af (N := N)) (fun _ => 1) z := by
  funext z i; simp [fr, af_mu]

theorem fr_deriv (z : Fin N → ℝ) : HasFDerivAt fr (LinearMap.toContinuousLinearMap
    ((2 : ℝ) • Cov (af (N := N)) (fun _ => 1) z).mulVecLin) z := by
  rw [fr_eq]
  refine ((mu_deriv (a := af (N := N)) (c := fun _ => 1) (fun _ => one_pos) z).const_smul
    (2 : ℝ)).congr_fderiv ?_
  ext y i
  simp [smul_mulVec]

theorem fr_inj : Function.Injective (fr (N := N)) := fun z z' h => by
  refine mu_inj (a := af (N := N)) (c := fun _ => 1) (fun _ => one_pos) af_span ?_
  rw [fr_eq] at h
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

theorem fr_cont : Continuous (fr (N := N)) := continuous_pi fun i => xz_cont i.castSucc

/-- The open simplex in the first `N` coordinates. -/
def Sy (N : ℕ) : Set (Fin N → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}

/-- Add the last coordinate. -/
def cl (y : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.snoc y (1 - ∑ i, y i)

theorem cl_cont : Continuous (cl (N := N)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [cl, Fin.snoc_last]; fun_prop
  · simp only [cl, Fin.snoc_castSucc]; fun_prop

theorem cl_fr (z : Fin N → ℝ) : cl (fr z) = xz z := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [cl, Fin.snoc_last, fr]; linarith [xz_sum' z]
  · simp [cl, fr]

theorem fr_mem (z : Fin N → ℝ) : fr z ∈ Sy N :=
  ⟨fun i => xz_pos z _, by have := xz_sum' z; have := xz_pos z (Fin.last N); simp only [fr]; linarith⟩

theorem xz_mem (z : Fin N → ℝ) : xz z ∈ simplex N := ⟨xz_pos z, xz_sum z⟩

theorem xz_surj {x : Fin (N + 1) → ℝ} (hx : x ∈ simplex N) :
    xz (lg fun i : Fin N => x i.castSucc / x (Fin.last N)) = x := by
  have h0 := hx.1 (Fin.last N)
  have ht : (fun i : Fin N => x i.castSucc / x (Fin.last N)) ∈ orth N :=
    fun i => div_pos (hx.1 _) h0
  have hs := hx.2
  rw [Fin.sum_univ_castSucc] at hs
  have hT : 1 + ∑ i : Fin N, x i.castSucc / x (Fin.last N) = 1 / x (Fin.last N) := by
    rw [← Finset.sum_div]; field_simp; linarith
  funext j
  rw [xz, TT_lg ht, hT]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [zz]
  · simp only [zz, Fin.snoc_castSucc]
    have := congrFun (ex_lg ht) i
    simp only [ex] at this
    rw [this]; field_simp

theorem fr_surj {y : Fin N → ℝ} (hy : y ∈ Sy N) : ∃ z, fr z = y := by
  have hx : cl y ∈ simplex N := by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [cl, Fin.snoc_last]; linarith [hy.2]
      · simpa [cl] using hy.1 i
    · rw [Fin.sum_univ_castSucc]; simp [cl]
  refine ⟨lg fun i : Fin N => cl y i.castSucc / cl y (Fin.last N), funext fun i => ?_⟩
  · have := congrFun (xz_surj hx) i.castSucc
    rw [fr, this]; simp [cl]

theorem fr_lint {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) (hBo : B ⊆ Sy N)
    (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ y in B, g y = ∫⁻ z in fr ⁻¹' B, ENNReal.ofReal (DD' z / 2 ^ N) * g (fr z) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (fr_cont.measurable hB)
    (fun z _ => (fr_deriv z).hasFDerivWithinAt) fr_inj.injOn g
  rw [Set.image_preimage_eq_of_subset fun y hy => fr_surj (hBo hy)] at h
  rw [h]
  refine lintegral_congr fun z => ?_
  have hd : (LinearMap.toContinuousLinearMap
      ((2 : ℝ) • Cov (af (N := N)) (fun _ => 1) z).mulVecLin).det = DD' z / 2 ^ N := by
    change LinearMap.det ((2 : ℝ) • Cov (af (N := N)) (fun _ => 1) z).mulVecLin = _
    rw [← toLin'_apply', LinearMap.det_toLin', af_det]
  rw [hd, abs_of_pos (div_pos (DD'_pos z) (by positivity))]

/-- `Dir(1/2,…,1/2)(A) = ∫_{x(z) ∈ A} κ 2^{-N} √(x₁…x_n) dz`. -/
theorem dir_eq {A : Set (Fin (N + 1) → ℝ)} (hA : MeasurableSet A) :
    dirHalf N A = ∫⁻ z in xz ⁻¹' A, ENNReal.ofReal (kap N / 2 ^ N * √(DD' z)) := by
  have hS : MeasurableSet (Sy N) := by
    have : Sy N = (⋂ i, {y | 0 < y i}) ∩ {y | ∑ i, y i < 1} := by ext; simp [Sy]
    rw [this]
    exact ((isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  have hcA : MeasurableSet (cl ⁻¹' A) := cl_cont.measurable hA
  have h1 : dirHalf N A = ∫⁻ y in cl ⁻¹' A ∩ Sy N, ENNReal.ofReal (kap N *
      ((∏ i, y i) * (1 - ∑ i, y i)) ^ (-(1 / 2) : ℝ)) := by
    change Measure.map cl _ A = _
    rw [Measure.map_apply cl_cont.measurable hA, withDensity_apply _ hcA,
      Measure.restrict_restrict hcA]
    rfl
  rw [h1, fr_lint (hcA.inter hS) Set.inter_subset_right]
  have h2 : fr ⁻¹' (cl ⁻¹' A ∩ Sy N) = xz ⁻¹' A := by
    ext z; simp [cl_fr, fr_mem]
  rw [h2]
  refine lintegral_congr fun z => ?_
  have hD := DD'_pos z
  have h3 : (∏ i, fr z i) * (1 - ∑ i, fr z i) = DD' z := by
    have : 1 - ∑ i, fr z i = xz z (Fin.last N) := by simp only [fr]; linarith [xz_sum' z]
    rw [this, DD', Fin.prod_univ_castSucc]; rfl
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : DD' z * DD' z ^ (-(1 / 2) : ℝ) = √(DD' z) := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one (DD' z)]
    rw [← Real.rpow_add hD]; norm_num
  rw [← h4]; ring

/-- The density in the `z` variables. -/
noncomputable def dz (N d : ℕ) (z : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kap N / 2 ^ N * √(Cv (d - 1) z).det)

theorem xz_meas : Measurable (xz (N := N)) := (continuous_pi xz_cont).measurable

end DHEQ
