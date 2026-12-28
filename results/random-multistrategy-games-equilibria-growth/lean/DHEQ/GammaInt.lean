import DHEQ.Gauss

/-! Two integrals over `ℝ^N` by the Gamma trick: Cauchy and Dirichlet. -/

open MeasureTheory
open scoped ENNReal

namespace DHEQ

theorem gamma_lint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (a - 1) * Real.exp (-(b * r))) =
      ENNReal.ofReal ((1 / b) ^ a * Real.Gamma a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  have hpos : 0 < (1 / b) ^ a * Real.Gamma a := by
    have := Real.Gamma_pos_of_pos ha; positivity
  have hi : IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(b * r))) (Set.Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at h
    linarith
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
  have : (0 : ℝ) < r := hr
  simp only [Pi.zero_apply]; positivity

/-- Common form of the Cauchy and Dirichlet integrals. -/
theorem gamma_trick (N : ℕ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) (s : ℝ → ℝ) (hs : Measurable s)
    (hs0 : ∀ t, 0 ≤ s t)
    (H : ∀ r : ℝ, 0 < r → ∫⁻ t, h t * ENNReal.ofReal (Real.exp (-(s t * r))) =
      ENNReal.ofReal √(Real.pi / r)) :
    ∫⁻ t : Fin N → ℝ, (∏ i, h (t i)) *
      ENNReal.ofReal ((1 + ∑ i, s (t i)) ^ (-(((N : ℝ) + 1) / 2))) =
    ENNReal.ofReal (Real.pi ^ (((N : ℝ) + 1) / 2) / Real.Gamma (((N : ℝ) + 1) / 2)) := by
  set a : ℝ := ((N : ℝ) + 1) / 2 with ha
  have ha0 : 0 < a := by positivity
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hS0 : ∀ t : Fin N → ℝ, 0 < 1 + ∑ i, s (t i) := fun t => by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hs0 (t i)
    linarith
  have hSm : Measurable fun t : Fin N → ℝ => ∑ i, s (t i) := by fun_prop
  have hPm : Measurable fun t : Fin N → ℝ => ∏ i, h (t i) := by fun_prop
  have hGne : ENNReal.ofReal (Real.Gamma a) ≠ 0 := by simpa using hG
  have h1 : ENNReal.ofReal (Real.Gamma a) * ∫⁻ t : Fin N → ℝ, (∏ i, h (t i)) *
      ENNReal.ofReal ((1 + ∑ i, s (t i)) ^ (-a)) =
      ∫⁻ t : Fin N → ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), (∏ i, h (t i)) *
        ENNReal.ofReal (r ^ (a - 1) * Real.exp (-((1 + ∑ i, s (t i)) * r))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun t => ?_
    rw [lintegral_const_mul _ (by fun_prop), gamma_lint ha0 (hS0 t), mul_left_comm,
      ← ENNReal.ofReal_mul hG.le, one_div, Real.inv_rpow (hS0 t).le, ← Real.rpow_neg (hS0 t).le,
      mul_comm (Real.Gamma a)]
  have h2 : ∫⁻ t : Fin N → ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), (∏ i, h (t i)) *
        ENNReal.ofReal (r ^ (a - 1) * Real.exp (-((1 + ∑ i, s (t i)) * r))) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.pi ^ ((N : ℝ) / 2)) *
        ENNReal.ofReal (r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * r))) := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : (0 : ℝ) < r := hr
    have e1 : ∀ t : Fin N → ℝ, (∏ i, h (t i)) *
        ENNReal.ofReal (r ^ (a - 1) * Real.exp (-((1 + ∑ i, s (t i)) * r))) =
        ENNReal.ofReal (r ^ (a - 1) * Real.exp (-(1 * r))) *
          ∏ i, (h (t i) * ENNReal.ofReal (Real.exp (-(s (t i) * r)))) := by
      intro t
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
        ← Real.exp_sum, mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← Real.exp_add]
      congr 4
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    simp_rw [e1]
    rw [lintegral_const_mul _ (by fun_prop)]
    have e2 := lint_pi (ι := Fin N) (volume : Measure ℝ)
      (fun _ t => h t * ENNReal.ofReal (Real.exp (-(s t * r)))) fun _ => by fun_prop
    rw [← volume_pi] at e2
    rw [e2, H r hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp := Real.pi_pos
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.div_rpow hp.le hr.le, show (1 / 2 : ℝ) * N = N / 2 by ring,
      show a - 1 = (1 / 2 - 1 : ℝ) + N / 2 by rw [ha]; ring, Real.rpow_add hr]
    field_simp
  rw [h2, lintegral_const_mul _ (by fun_prop), gamma_lint (by norm_num) one_pos,
    Real.Gamma_one_half_eq, ← ENNReal.ofReal_mul (by positivity)] at h1
  rw [ENNReal.ofReal_div_of_pos hG, ENNReal.eq_div_iff hGne ENNReal.ofReal_ne_top, h1]
  congr 1
  rw [div_one, Real.one_rpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  congr 1; rw [ha]; ring

/-- Cauchy integral. -/
theorem cauchy_int (N : ℕ) :
    ∫⁻ t : Fin N → ℝ, ENNReal.ofReal ((1 + ∑ i, t i ^ 2) ^ (-(((N : ℝ) + 1) / 2))) =
    ENNReal.ofReal (Real.pi ^ (((N : ℝ) + 1) / 2) / Real.Gamma (((N : ℝ) + 1) / 2)) := by
  have := gamma_trick N (fun _ => 1) measurable_const (fun t => t ^ 2) (by fun_prop)
    (fun t => sq_nonneg t) fun r hr => by
      simp only [one_mul]
      have e : ∀ t : ℝ, Real.exp (-(t ^ 2 * r)) = Real.exp (-r * t ^ 2) := fun t => by ring_nf
      simp_rw [e]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hr)
        (ae_of_all _ fun t => (Real.exp_pos _).le), integral_gaussian]
  simpa using this

/-- Dirichlet integral with all parameters `1/2`, on the orthant. -/
theorem dirichlet_int (N : ℕ) :
    ∫⁻ t in {t : Fin N → ℝ | ∀ i, 0 < t i}, ENNReal.ofReal ((∏ i, t i) ^ (-(1 / 2) : ℝ) *
      (1 + ∑ i, t i) ^ (-(((N : ℝ) + 1) / 2))) =
    ENNReal.ofReal (Real.pi ^ (((N : ℝ) + 1) / 2) / Real.Gamma (((N : ℝ) + 1) / 2)) := by
  have h := gamma_trick N
    ((Set.Ioi (0 : ℝ)).indicator fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)))
    ((by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))).indicator
      measurableSet_Ioi) (fun t => max t 0) (by fun_prop)
    (fun t => le_max_right _ _) fun r hr => by
      have e : ∀ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) t *
          ENNReal.ofReal (Real.exp (-(max t 0 * r))) = (Set.Ioi (0 : ℝ)).indicator (fun t =>
            ENNReal.ofReal (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r * t)))) t := by
        intro t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · have ht' : (0 : ℝ) < t := ht
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, max_eq_left ht'.le,
            ← ENNReal.ofReal_mul (by positivity), mul_comm t r]
          norm_num
        · simp [Set.indicator_of_notMem ht]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Ioi, gamma_lint (by norm_num) hr,
        Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      congr 2; ring
  rw [← h, ← lintegral_indicator (by
    have : {t : Fin N → ℝ | ∀ i, 0 < t i} = Set.univ.pi fun _ => Set.Ioi 0 := by ext; simp
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ {t : Fin N → ℝ | ∀ i, 0 < t i}
  · have ht' : ∀ i, 0 < t i := ht
    rw [Set.indicator_of_mem ht]
    simp only [Set.indicator_of_mem (show _ ∈ Set.Ioi (0 : ℝ) from ht' _), max_eq_left (ht' _).le]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.rpow_pos_of_pos (ht' i) _).le,
      Real.finsetProd_rpow _ _ fun i _ => (ht' i).le, ← ENNReal.ofReal_mul]
    exact (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => ht' i) _).le
  · rw [Set.indicator_of_notMem ht]
    simp only [Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨i, hi⟩ := ht
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]

end DHEQ
