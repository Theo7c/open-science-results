import DHEQ.Weights
import DHEQ.Four
import DHEQ.ByParts

/-! Step 5: `Cov_z / m → (diag x - x xᵀ)/2`, and the limit of `√det Cov_z / m^{N/2}`. -/

open MeasureTheory Filter Topology Matrix
open scoped ComplexConjugate

namespace DHEQ

variable {N : ℕ}

noncomputable def Mom (x : Fin (N + 1) → ℝ) (n : ℕ) (o o' : Option (Fin N)) : ℝ :=
  ∑ k : Idx N (n + 1), bk x k ^ 2 * (yk x k o * yk x k o')

noncomputable def Lim (p : Fin N → ℝ) (p0 : ℝ) (o o' : Option (Fin N)) : ℂ :=
  ∫ s, (Real.exp (-qq p p0 s) : ℂ) * (hh p o s * conj (hh p o' s))

theorem mom_lim {x : Fin (N + 1) → ℝ} (hx : ∀ j, 0 < x j)
    (h1 : x (Fin.last N) + ∑ j : Fin N, x j.castSucc = 1) (o o' : Option (Fin N)) :
    Tendsto (fun n => ((Mom x n o o' / Mom x n none none : ℝ) : ℂ)) atTop
      (𝓝 (Lim (fun j => x j.castSucc) (x (Fin.last N)) o o' /
        Lim (fun j => x j.castSucc) (x (Fin.last N)) none none)) := by
  have hp : ∀ j : Fin N, 0 < x j.castSucc := fun j => hx _
  have hG : Lim (fun j => x j.castSucc) (x (Fin.last N)) none none ≠ 0 := by
    have : Lim (fun j => x j.castSucc) (x (Fin.last N)) none none =
        ((∫ s, gg (fun j => x j.castSucc) (x (Fin.last N)) s : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; simp [Lim, hh, gg]
    rw [this]; exact_mod_cast (G_pos hp (hx _)).ne'
  have h2 := (laplace hp (hx _) h1 o o').div (laplace hp (hx _) h1 none none) hG
  refine h2.congr fun n => ?_
  have key : ∀ o o', ∫ s, (cube N).indicator
      (JJ (fun j => x j.castSucc) (x (Fin.last N)) n o o') (sc n s) =
      ((|(((√((n : ℝ) + 1))⁻¹ ^ Module.finrank ℝ (Fin N → ℝ))⁻¹)| : ℝ) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) ^ N * (Mom x n o o' : ℂ)) := by
    intro o o'
    simp only [sc]
    rw [Measure.integral_comp_smul volume, integral_indicator cube_meas, parseval,
      Complex.real_smul]
    rfl
  rw [Pi.div_apply, key, key]
  have hr : 0 < √((n : ℝ) + 1) := by positivity
  have c1 : ((|(((√((n : ℝ) + 1))⁻¹ ^ Module.finrank ℝ (Fin N → ℝ))⁻¹)| : ℝ) : ℂ) ≠ 0 := by
    have : 0 < |(((√((n : ℝ) + 1))⁻¹ ^ Module.finrank ℝ (Fin N → ℝ))⁻¹)| :=
      abs_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have c2 : (((2 * Real.pi : ℝ) : ℂ) ^ N) ≠ 0 := by
    have := Real.pi_pos
    exact pow_ne_zero _ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')
  rw [mul_div_mul_left _ _ c1, mul_div_mul_left _ _ c2]
  push_cast; rfl

theorem mom_lim_real {x : Fin (N + 1) → ℝ} (hx : ∀ j, 0 < x j)
    (h1 : x (Fin.last N) + ∑ j : Fin N, x j.castSucc = 1) (i j : Fin N) :
    Tendsto (fun n => Mom x n (some i) (some j) / Mom x n none none) atTop
      (𝓝 ((1 / 2) * (x i.castSucc * ((if i = j then 1 else 0) - x j.castSucc)))) ∧
    Tendsto (fun n => Mom x n (some i) none / Mom x n none none) atTop (𝓝 0) := by
  have hp : ∀ j : Fin N, 0 < x j.castSucc := fun j => hx _
  have hGp := G_pos hp (hx (Fin.last N))
  have e0 : Lim (fun j => x j.castSucc) (x (Fin.last N)) none none =
      ((∫ s, gg (fun j => x j.castSucc) (x (Fin.last N)) s : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp [Lim, hh, gg]
  have e1 : Lim (fun j => x j.castSucc) (x (Fin.last N)) (some i) (some j) =
      ((∫ s, LL (fun j => x j.castSucc) i s * LL (fun j => x j.castSucc) j s *
        gg (fun j => x j.castSucc) (x (Fin.last N)) s : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, Lim]
    congr 1; funext s
    simp only [hh, gg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination (-(Complex.exp (-(qq (fun j => x j.castSucc) (x (Fin.last N)) s : ℂ)) *
      (LL (fun j => x j.castSucc) i s : ℂ) * (LL (fun j => x j.castSucc) j s : ℂ))) * Complex.I_sq
  have e2 : Lim (fun j => x j.castSucc) (x (Fin.last N)) (some i) none = 0 := by
    have : Lim (fun j => x j.castSucc) (x (Fin.last N)) (some i) none = Complex.I *
      ((∫ s, LL (fun j => x j.castSucc) i s * gg (fun j => x j.castSucc) (x (Fin.last N)) s : ℝ) :
        ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul, Lim]
      congr 1; funext s
      simp only [hh, gg, map_one]; push_cast; ring
    rw [this, int_LL]; simp
  constructor
  · have h := (Complex.continuous_re.tendsto _).comp (mom_lim hx h1 (some i) (some j))
    rw [e0, e1, int_LL_LL hp (hx _) h1, ← Complex.ofReal_div, Complex.ofReal_re,
      mul_div_cancel_right₀ _ hGp.ne'] at h
    exact h
  · have h := (Complex.continuous_re.tendsto _).comp (mom_lim hx h1 (some i) none)
    rw [e2, zero_div, Complex.zero_re] at h
    exact h

theorem Wt_eq {m : ℕ} (k : Idx N m) (z : Fin N → ℝ) :
    Wt ak ck k z = TT z ^ (2 * m) * bk (xz z) k ^ 2 := by
  have hT := (TT_pos z).ne'
  have h1 : ∏ j, xz z j ^ k.1 j = (∏ j, Real.exp (zz z j / 2) ^ k.1 j) / TT z ^ m := by
    simp only [xz, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, idx_sum]
  have h2 : (∏ j, Real.exp (zz z j / 2) ^ k.1 j) ^ 2 = ∏ j, Real.exp (zz z j) ^ k.1 j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm (k.1 j) 2, pow_mul, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [Wt, exp_ak, ← h2, bk, h1, ck, pow_mul']
  field_simp

theorem Cv_eq (n : ℕ) (z : Fin N → ℝ) (i j : Fin N) :
    Cv (n + 1) z i j / ((n : ℝ) + 1) =
      Mom (xz z) n (some i) (some j) / Mom (xz z) n none none -
      (Mom (xz z) n (some i) none / Mom (xz z) n none none) *
      (Mom (xz z) n (some j) none / Mom (xz z) n none none) := by
  have hZ : 0 < Zf (ak (N := N) (m := n + 1)) ck z := Zf_pos ck_pos z
  have hT : 0 < TT z ^ (2 * (n + 1)) := pow_pos (TT_pos z) _
  set c := TT z ^ (2 * (n + 1))
  let w : Idx N (n + 1) → ℝ := fun k => bk (xz z) k ^ 2
  have hw : ∀ k, Wt ak ck k z = c * w k := fun k => Wt_eq k z
  have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : √((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hs0 : √((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have m0 : Mom (xz z) n none none = ∑ k, w k := by simp [Mom, yk, w]
  have m1 : ∀ i, Mom (xz z) n (some i) none =
      (∑ k, ak k i * w k - ((n : ℝ) + 1) * xz z i.castSucc * ∑ k, w k) /
        √((n + 1 : ℕ) : ℝ) := fun i => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [yk, w, ak]; push_cast; ring
  have m2 : Mom (xz z) n (some i) (some j) =
      (∑ k, ak k i * ak k j * w k - ((n : ℝ) + 1) * xz z j.castSucc * ∑ k, ak k i * w k -
        ((n : ℝ) + 1) * xz z i.castSucc * ∑ k, ak k j * w k +
        ((n : ℝ) + 1) * xz z i.castSucc * (((n : ℝ) + 1) * xz z j.castSucc) * ∑ k, w k) /
        ((n : ℝ) + 1) := by
    rw [← hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [yk, w, ak]; rw [hs]; field_simp; rw [hs]; push_cast; ring
  have z0 : Zf (ak (N := N) (m := n + 1)) ck z = c * ∑ k : Idx N (n + 1), w k := by
    rw [Zf, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hw k
  have z1 : ∀ i, ∑ k : Idx N (n + 1), ak k i * Wt ak ck k z = c * ∑ k, ak k i * w k := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hw]; ring
  have z2 : ∑ k : Idx N (n + 1), ak k i * ak k j * Wt ak ck k z =
      c * ∑ k, ak k i * ak k j * w k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hw]; ring
  have hS : (∑ k, w k) ≠ 0 := by
    intro h; rw [z0, h, mul_zero] at hZ; exact lt_irrefl _ hZ
  rw [m0, m1, m1, m2, Cv, Cov, of_apply, mu, mu, z0, z1, z1, z2,
    mul_div_mul_left _ _ hT.ne', mul_div_mul_left _ _ hT.ne', mul_div_mul_left _ _ hT.ne']
  generalize (∑ k, w k) = S0 at *
  generalize (∑ k : Idx N (n + 1), ak k i * w k) = S1
  generalize (∑ k : Idx N (n + 1), ak k j * w k) = S2
  generalize (∑ k : Idx N (n + 1), ak k i * ak k j * w k) = S3
  rw [← hs]
  generalize √((n + 1 : ℕ) : ℝ) = r at *
  field_simp
  ring

/-- Step 5. -/
theorem cov_lim (z : Fin N → ℝ) (i j : Fin N) :
    Tendsto (fun n : ℕ => Cv (n + 1) z i j / ((n : ℝ) + 1)) atTop
      (𝓝 ((1 / 2) * (xz z i.castSucc * ((if i = j then 1 else 0) - xz z j.castSucc)))) := by
  have a := mom_lim_real (xz_pos z) (xz_sum' z) i j
  have b := mom_lim_real (xz_pos z) (xz_sum' z) j j
  have h := a.1.sub (a.2.mul b.2)
  rw [mul_zero, sub_zero] at h
  exact h.congr fun n => (Cv_eq n z i j).symm

theorem det_simplex (p : Fin N → ℝ) :
    (of fun i j => p i * ((if i = j then 1 else 0) - p j) : Matrix (Fin N) (Fin N) ℝ).det =
      (∏ i, p i) * (1 - ∑ i, p i) := by
  have h : (of fun i j => p i * ((if i = j then 1 else 0) - p j) : Matrix (Fin N) (Fin N) ℝ) =
      diagonal p * (1 - replicateCol Unit (fun _ => (1 : ℝ)) * replicateRow Unit p) := by
    ext i j; rw [diagonal_mul]; simp [mul_apply, one_apply]
  rw [h, det_mul, det_diagonal, det_one_sub_mul_comm, det_unique]
  simp [mul_apply]

/-- `h_m → h` pointwise, with `h = 2^{-N/2} √(x₁…x_n)`. -/
theorem hm_lim (z : Fin N → ℝ) :
    Tendsto (fun n : ℕ => √(Cv (n + 1) z).det / √((n : ℝ) + 1) ^ N) atTop
      (𝓝 (√(∏ j, xz z j) / √2 ^ N)) := by
  have h1 : Tendsto (fun n : ℕ => (of fun i j => Cv (n + 1) z i j / ((n : ℝ) + 1) :
      Matrix (Fin N) (Fin N) ℝ)) atTop (𝓝 (of fun i j =>
        (1 / 2) * (xz z i.castSucc * ((if i = j then 1 else 0) - xz z j.castSucc)))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => cov_lim z i j
  have h2 := ((continuous_id.matrix_det (n := Fin N) (R := ℝ)).tendsto _).comp h1
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  have e1 : (of fun i j => (1 / 2 : ℝ) * (xz z i.castSucc *
      ((if i = j then 1 else 0) - xz z j.castSucc)) : Matrix (Fin N) (Fin N) ℝ) =
      (1 / 2 : ℝ) • of fun i j => xz z i.castSucc * ((if i = j then 1 else 0) - xz z j.castSucc) := by
    ext; simp
  have e2 : 1 - ∑ i : Fin N, xz z i.castSucc = xz z (Fin.last N) := by linarith [xz_sum' z]
  simp only [id] at h3
  rw [e1, det_smul, det_simplex (fun i : Fin N => xz z i.castSucc), e2,
    ← Fin.prod_univ_castSucc (fun j => xz z j), Fintype.card_fin,
    Real.sqrt_mul (by positivity), one_div, inv_pow, Real.sqrt_inv] at h3
  have e3 : ∀ a : ℝ, 0 ≤ a → √(a ^ N) = √a ^ N := fun a ha => by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt ha]
  rw [e3 2 (by norm_num), inv_mul_eq_div] at h3
  refine h3.congr fun n => ?_
  have e4 : (of fun i j => Cv (n + 1) z i j / ((n : ℝ) + 1) : Matrix (Fin N) (Fin N) ℝ) =
      ((n : ℝ) + 1)⁻¹ • Cv (n + 1) z := by
    ext; simp [div_eq_inv_mul]
  simp only [Function.comp]
  rw [e4, det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity), inv_pow, Real.sqrt_inv,
    e3 _ (by positivity), inv_mul_eq_div]

end DHEQ
