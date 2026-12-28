import DHEQ.Laplace

/-! The limiting Gaussian integrals, by integration by parts. -/

open MeasureTheory Filter Topology

namespace DHEQ

variable {N : ℕ} {p : Fin N → ℝ} {p0 : ℝ}

noncomputable def gg (p : Fin N → ℝ) (p0 : ℝ) (s : Fin N → ℝ) : ℝ := Real.exp (-qq p p0 s)

theorem LL_deriv (i : Fin N) (s : Fin N → ℝ) :
    HasFDerivAt (LL p i) (p i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i -
      ∑ l, p l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)) s :=
  ((hasFDerivAt_apply i s).sub
    (HasFDerivAt.fun_sum fun l _ => (hasFDerivAt_apply l s).const_mul (p l))).const_mul (p i)

theorem sq_fd {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ} {s : Fin N → ℝ}
    (h : HasFDerivAt f f' s) : HasFDerivAt (fun s => f s ^ 2) ((2 * f s) • f') s := by
  have h1 := h.mul h
  have e : (fun s => f s ^ 2) = f * f := by funext s; simp [sq]
  rw [e]
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem gg_deriv (h1 : p0 + ∑ j, p j = 1) (s : Fin N → ℝ) :
    HasFDerivAt (gg p p0) (gg p p0 s • -∑ j, (2 * LL p j s) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j) s := by
  have hS : HasFDerivAt (fun s : Fin N → ℝ => ∑ l, p l * s l)
      (∑ l, p l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l) s :=
    HasFDerivAt.fun_sum fun l _ => (hasFDerivAt_apply l s).const_mul (p l)
  have hQ : HasFDerivAt (fun s : Fin N → ℝ => ∑ l, p l * s l ^ 2)
      (∑ l, p l • ((2 * s l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)) s :=
    HasFDerivAt.fun_sum fun l _ => (sq_fd (hasFDerivAt_apply l s)).const_mul (p l)
  have h2 := hQ.sub (sq_fd hS)
  have h3 : gg p p0 = fun s => Real.exp (-(∑ j, p j * s j ^ 2 - (∑ j, p j * s j) ^ 2)) := by
    funext s; rw [gg, qq_eq h1]
  rw [h3]
  refine h2.neg.exp.congr_fderiv ?_
  congr 2
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LL, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem LL_cont (i : Fin N) : Continuous (LL p i) := by unfold LL; fun_prop
theorem gg_cont : Continuous (gg p p0) := by unfold gg qq; fun_prop
theorem gg_pos (s : Fin N → ℝ) : 0 < gg p p0 s := Real.exp_pos _

theorem LL_bound (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1) (i : Fin N)
    (s : Fin N → ℝ) : |LL p i s| ≤ 1 + 2 * ‖s‖ := by
  have := hh_bound hp h0 h1 (some i) s
  rwa [hh, norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at this

theorem gg_integrable (hp : ∀ j, 0 < p j) (h0 : 0 < p0) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (hb : ∀ s, |f s| ≤ (1 + 2 * ‖s‖) ^ 2) :
    Integrable fun s => f s * gg p p0 s := by
  obtain ⟨δ, hδ, hq, -⟩ := exists_delta hp h0
  refine (bound_int (N := N) hδ).mono' (hf.mul gg_cont).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gg_pos s).le]
  exact mul_le_mul (hb s) (Real.exp_le_exp.2 (neg_le_neg (hq s))) (gg_pos s).le (by positivity)

theorem one_le_b (s : Fin N → ℝ) : 1 ≤ (1 + 2 * ‖s‖) ^ 2 := by
  nlinarith [norm_nonneg s]

theorem gg_int (hp : ∀ j, 0 < p j) (h0 : 0 < p0) : Integrable (gg p p0) := by
  simpa using gg_integrable hp h0 (f := fun _ => 1) continuous_const
    fun s => by simpa using one_le_b s

theorem G_pos (hp : ∀ j, 0 < p j) (h0 : 0 < p0) : 0 < ∫ s, gg p p0 s := by
  rw [integral_pos_iff_support_of_nonneg (fun s => (gg_pos s).le) (gg_int hp h0)]
  have : Function.support (gg p p0) = Set.univ := by
    ext s; simpa using (gg_pos s).ne'
  rw [this]; exact isOpen_univ.measure_pos volume Set.univ_nonempty

theorem int_LL_LL (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1) (i j : Fin N) :
    ∫ s, LL p i s * LL p j s * gg p p0 s =
      (1 / 2) * (p i * ((if i = j then 1 else 0) - p j)) * ∫ s, gg p p0 s := by
  have hb := LL_bound hp h0 h1
  have e1 : ∀ s, fderiv ℝ (LL p i) s (Pi.single j 1) =
      p i * ((if i = j then 1 else 0) - p j) := fun s => by
    rw [(LL_deriv i s).fderiv]
    simp [_root_.sum_apply, Pi.single_apply]
  have e2 : ∀ s, fderiv ℝ (gg p p0) s (Pi.single j 1) = -2 * LL p j s * gg p p0 s := fun s => by
    rw [(gg_deriv h1 s).fderiv]
    simp [_root_.sum_apply, Pi.single_apply]; ring
  have hi2 : Integrable fun s => LL p i s * LL p j s * gg p p0 s :=
    gg_integrable hp h0 ((LL_cont i).mul (LL_cont j)) fun s => by
      rw [abs_mul, sq]
      exact mul_le_mul (hb i s) (hb j s) (abs_nonneg _) (by positivity)
  have hi1 : Integrable fun s => LL p i s * gg p p0 s :=
    gg_integrable hp h0 (LL_cont i) fun s => (hb i s).trans (by nlinarith [norm_nonneg s])
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := LL p i)
    (g := gg p p0) (v := Pi.single j 1)
    (by simp_rw [e1]; exact (gg_int hp h0).const_mul _)
    (by simp_rw [e2]; refine (hi2.const_mul (-2)).congr (ae_of_all _ fun s => ?_); ring)
    hi1 (fun s _ => (LL_deriv i s).differentiableAt) (fun s _ => (gg_deriv h1 s).differentiableAt)
  simp_rw [e1, e2] at h
  rw [integral_const_mul] at h
  have e3 : ∫ s, LL p i s * (-2 * LL p j s * gg p p0 s) =
      -2 * ∫ s, LL p i s * LL p j s * gg p p0 s := by
    rw [← integral_const_mul]; congr 1; funext s; ring
  rw [e3] at h
  linarith

theorem int_LL (i : Fin N) : ∫ s, LL p i s * gg p p0 s = 0 := by
  have h := integral_neg_eq_self (fun s => LL p i s * gg p p0 s) (volume : Measure (Fin N → ℝ))
  have e : ∀ s, LL p i (-s) * gg p p0 (-s) = -(LL p i s * gg p p0 s) := by
    intro s
    have e1 : LL p i (-s) = -LL p i s := by simp [LL]; ring
    have e2 : gg p p0 (-s) = gg p p0 s := by
      simp only [gg, qq, Pi.neg_apply, neg_sq]
      congr 5
      funext j; congr 1; funext l; ring
    rw [e1, e2]; ring
  simp_rw [e, integral_neg] at h
  linarith

end DHEQ
