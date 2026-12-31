import SB10.Converse
import SB10.LastK

/-!
# PROOF.md 6b: a dependent law on the circle with `I1 = I2 = 0` at `N = 3`, `k = 1`

`X`, `Y` take values in `ℝ/ℤ` with arc distance (Mathlib's norm on `AddCircle 1`); the joint density
is `1 + t cos 2π(x + 2y)`.

The expansion in `t` follows PROOF.md. The last step differs: instead of computing `w_B`, the terms with
the centre are killed by replacing every `αᵢ`, `βᵢ` (twice the arc distances) by `1 - αᵢ`, `1 - βᵢ`,
which leaves both tables unchanged and flips the sign of the weight.
-/

namespace SB10

-- needed for the Borel structure on products of four circles
set_option synthInstance.maxSize 1000

open Finset Equiv MeasureTheory
open scoped ENNReal ComplexConjugate Real

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The circle `ℝ/ℤ`. -/
abbrev T1 := AddCircle (1 : ℝ)

instance : IsProbabilityMeasure (volume : Measure T1) := ⟨by rw [AddCircle.measure_univ]; simp⟩

/-- The character `exp 2πi(x + 2y)`. -/
noncomputable def chr (z : T1 × T1) : ℂ := fourier 1 z.1 * fourier 2 z.2

/-- The density `1 + t cos 2π(x + 2y)`. -/
noncomputable def dens (t : ℝ) (z : T1 × T1) : ℝ := 1 + t * (chr z).re

/-- The joint law of PROOF.md 6b. -/
noncomputable def circleLaw (t : ℝ) : Measure (T1 × T1) :=
  volume.withDensity fun z => ENNReal.ofReal (dens t z)

lemma continuous_chr : Continuous chr :=
  ((fourier 1).continuous.comp continuous_fst).mul ((fourier 2).continuous.comp continuous_snd)

lemma fourier_add_arg (n : ℤ) (x y : T1) : fourier n (x + y) = fourier n x * fourier n y := by
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

lemma chr_add (z w : T1 × T1) : chr (z + w) = chr z * chr w := by
  unfold chr
  rw [Prod.fst_add, Prod.snd_add, fourier_add_arg, fourier_add_arg]
  ring

lemma norm_chr (z : T1 × T1) : ‖chr z‖ = 1 := by
  unfold chr
  rw [norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe, mul_one]

lemma abs_re_chr (z : T1 × T1) : |(chr z).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_chr z).le

lemma dens_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z : T1 × T1) : 0 ≤ dens t z := by
  have := abs_le.1 (abs_re_chr z)
  unfold dens
  nlinarith

lemma continuous_dens (t : ℝ) : Continuous (dens t) :=
  continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_chr))

instance : (volume : Measure (T1 × T1)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ## Integrals of the character -/

lemma integral_re_chr_pow (c : ℂ) (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    ∫ z : T1 × T1, (c * chr z ^ m).re = 0 := by
  set s : T1 × T1 := ((((2 * m : ℝ))⁻¹ : ℝ), 0) with hs
  have hchr : chr s ^ m = -1 := by
    have hm0 : (m : ℂ) ≠ 0 := by
      rcases hm with rfl | rfl | rfl <;> norm_num
    have h2 : fourier 2 (0 : T1) = 1 := by
      rw [fourier_apply, smul_zero, AddCircle.toCircle_zero, Circle.coe_one]
    simp only [chr, hs]
    rw [h2, mul_one, fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have h : ∫ z : T1 × T1, (c * chr (z + s) ^ m).re = ∫ z : T1 × T1, (c * chr z ^ m).re :=
    integral_add_right_eq_self (fun z => (c * chr z ^ m).re) s
  have e : (fun z : T1 × T1 => (c * chr (z + s) ^ m).re) = fun z => -(c * chr z ^ m).re := by
    funext z
    rw [chr_add, mul_pow, hchr, mul_neg_one, mul_neg, Complex.neg_re]
  rw [e, integral_neg] at h
  linarith

lemma integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma re_mul_re (a b : ℂ) : a.re * b.re = ((a * b).re + (a * conj b).re) / 2 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma chr_mul_conj (z : T1 × T1) : chr z * conj (chr z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chr]; norm_num

lemma cont_term (c : ℂ) (m : ℕ) : Continuous fun z : T1 × T1 => (c * chr z ^ m).re :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_chr.pow m))

/-- `∫ r(z + u) r(z + v) dz = cos(u - v)/2`. -/
lemma integral_two (u v : T1 × T1) :
    ∫ z : T1 × T1, (chr (z + u)).re * (chr (z + v)).re = (chr u * conj (chr v)).re / 2 := by
  have e : (fun z => (chr (z + u)).re * (chr (z + v)).re)
      = fun z => ((chr u * chr v) * chr z ^ 2).re / 2 + (chr u * conj (chr v)).re / 2 := by
    funext z
    rw [re_mul_re, chr_add, chr_add, add_div]
    congr 3
    · ring
    · rw [map_mul]
      linear_combination (chr u * conj (chr v)) * chr_mul_conj z
  rw [e, integral_add ((integrable_of_cont _ (cont_term _ 2)).div_const _) (integrable_const _),
    integral_div, integral_re_chr_pow _ 2 (Or.inr (Or.inl rfl)), integral_const, probReal_univ,
    one_smul, zero_div, zero_add]

lemma integral_three (u v : T1 × T1) :
    ∫ z : T1 × T1, (chr z).re * (chr (z + u)).re * (chr (z + v)).re = 0 := by
  set p := chr u with hp
  set q := chr v with hq
  have e : (fun z => (chr z).re * (chr (z + u)).re * (chr (z + v)).re)
      = fun z => ((p * q) * chr z ^ 3).re / 4 + ((p * conj q) * chr z ^ 1).re / 4
        + ((conj p * q) * chr z ^ 1).re / 4 + ((p * q) * chr z ^ 1).re / 4 := by
    funext z
    rw [chr_add, chr_add, ← hp, ← hq]
    set w := chr z with hw
    have h1 : w * conj w = 1 := chr_mul_conj z
    have expand : ∀ a b c : ℂ, a.re * b.re * c.re = ((a * b * c).re + (a * b * conj c).re
        + (a * conj b * c).re + (a * conj b * conj c).re) / 4 := by
      intro a b c
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have a1 : w * (w * p) * (w * q) = (p * q) * w ^ 3 := by ring
    have a2 : w * (w * p) * conj (w * q) = (p * conj q) * w ^ 1 := by
      rw [map_mul]; linear_combination (w * p * conj q) * h1
    have a3 : w * conj (w * p) * (w * q) = (conj p * q) * w ^ 1 := by
      rw [map_mul]; linear_combination (w * conj p * q) * h1
    have a4 : w * conj (w * p) * conj (w * q) = conj ((p * q) * w ^ 1) := by
      simp only [map_mul, map_pow, pow_one]
      linear_combination (conj p * conj q * conj w) * h1
    rw [expand, a1, a2, a3, a4, Complex.conj_re]
    ring
  have i : ∀ (c : ℂ) (m : ℕ), Integrable (fun z : T1 × T1 => (c * chr z ^ m).re / 4) volume :=
    fun c m => (integrable_of_cont _ (cont_term c m)).div_const _
  rw [e, integral_add (((i _ _).fun_add (i _ _)).fun_add (i _ _)) (i _ _),
    integral_add ((i _ _).fun_add (i _ _)) (i _ _), integral_add (i _ _) (i _ _),
    integral_div, integral_div, integral_div, integral_div,
    integral_re_chr_pow _ 3 (Or.inr (Or.inr rfl)), integral_re_chr_pow _ 1 (Or.inl rfl),
    integral_re_chr_pow _ 1 (Or.inl rfl), integral_re_chr_pow _ 1 (Or.inl rfl)]
  norm_num

lemma integral_one (u : T1 × T1) : ∫ z : T1 × T1, (chr (z + u)).re = 0 := by
  have := integral_re_chr_pow (chr u) 1 (Or.inl rfl)
  rw [← this]
  congr 1
  funext z
  rw [chr_add, pow_one, mul_comm]

/-- The integral over the position of the centre. -/
lemma integral_centre (t : ℝ) (u v : T1 × T1) :
    ∫ z : T1 × T1, dens t z * dens t (z + u) * dens t (z + v)
      = 1 + t ^ 2 / 2 * ((chr u).re + (chr v).re + (chr u * conj (chr v)).re) := by
  have c1 : ∀ w : T1 × T1, Continuous fun z => (chr (z + w)).re := fun w =>
    Complex.continuous_re.comp (continuous_chr.comp (continuous_id.add continuous_const))
  have e : (fun z => dens t z * dens t (z + u) * dens t (z + v))
      = fun z => 1
        + t * (chr (z + 0)).re + t * (chr (z + u)).re + t * (chr (z + v)).re
        + t ^ 2 * ((chr (z + 0)).re * (chr (z + u)).re)
        + t ^ 2 * ((chr (z + 0)).re * (chr (z + v)).re)
        + t ^ 2 * ((chr (z + u)).re * (chr (z + v)).re)
        + t ^ 3 * ((chr z).re * (chr (z + u)).re * (chr (z + v)).re) := by
    funext z
    unfold dens
    rw [add_zero]
    ring
  have c0 : Continuous fun z : T1 × T1 => (chr z).re := Complex.continuous_re.comp continuous_chr
  have k1 : ∀ w : T1 × T1, Integrable (fun z => t * (chr (z + w)).re) volume := fun w =>
    integrable_of_cont _ (continuous_const.mul (c1 w))
  have k2 : ∀ w w' : T1 × T1,
      Integrable (fun z => t ^ 2 * ((chr (z + w)).re * (chr (z + w')).re)) volume := fun w w' =>
    integrable_of_cont _ (continuous_const.mul ((c1 w).mul (c1 w')))
  have k3 : Integrable
      (fun z => t ^ 3 * ((chr z).re * (chr (z + u)).re * (chr (z + v)).re)) volume :=
    integrable_of_cont _ (continuous_const.mul ((c0.mul (c1 u)).mul (c1 v)))
  have s1 := (integrable_const (μ := (volume : Measure (T1 × T1))) (1 : ℝ)).fun_add (k1 0)
  have s2 := s1.fun_add (k1 u)
  have s3 := s2.fun_add (k1 v)
  have s4 := s3.fun_add (k2 0 u)
  have s5 := s4.fun_add (k2 0 v)
  have s6 := s5.fun_add (k2 u v)
  rw [e, integral_add s6 k3, integral_add s5 (k2 u v), integral_add s4 (k2 0 v),
    integral_add s3 (k2 0 u), integral_add s2 (k1 v), integral_add s1 (k1 u),
    integral_add (integrable_const _) (k1 0)]
  simp only [integral_const_mul]
  rw [integral_one, integral_one, integral_one, integral_two, integral_two, integral_two,
    integral_three, integral_const, probReal_univ, one_smul]
  have z0 : chr 0 = 1 := by
    unfold chr
    simp [fourier_apply, AddCircle.toCircle_zero]
  have cj : ∀ w : ℂ, (1 * conj w).re = w.re := fun w => by rw [one_mul, Complex.conj_re]
  rw [z0, cj, cj]
  ring

/-! ## The law and its marginals -/

lemma integral_dens (t : ℝ) : ∫ z : T1 × T1, dens t z = 1 := by
  have c0 : Continuous fun z : T1 × T1 => (chr z).re := Complex.continuous_re.comp continuous_chr
  have h := integral_one 0
  simp only [add_zero] at h
  unfold dens
  have i : Integrable (fun z : T1 × T1 => t * (chr z).re) volume :=
    integrable_of_cont _ (continuous_const.mul c0)
  rw [integral_add (integrable_const _) i, integral_const_mul, h, integral_const, probReal_univ, one_smul, mul_zero, add_zero]

lemma integral_circleLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (g : T1 × T1 → ℝ) :
    ∫ z, g z ∂(circleLaw t) = ∫ z, dens t z * g z := by
  rw [circleLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_dens t).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (dens_nonneg h0 h1 z)]

lemma prob_circleLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsProbabilityMeasure (circleLaw t) := by
  constructor
  rw [circleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_cont _ (continuous_dens t))
      (Filter.Eventually.of_forall (dens_nonneg h0 h1)), integral_dens, ENNReal.ofReal_one]

lemma circle_marginal_integral (n m : ℤ) (hm : m ≠ 0) (c : ℂ) (x : T1) :
    ∫ y : T1, (c * fourier m y).re = 0 := by
  set s : T1 := (((2 * (m : ℝ))⁻¹ : ℝ) : T1) with hs
  have hf : fourier m s = -1 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [hs, fourier_coe_apply, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have h : ∫ y : T1, (c * fourier m (y + s)).re = ∫ y : T1, (c * fourier m y).re :=
    integral_add_right_eq_self (fun y => (c * fourier m y).re) s
  have e : (fun y : T1 => (c * fourier m (y + s)).re) = fun y => -(c * fourier m y).re := by
    funext y
    rw [fourier_add_arg, hf, mul_neg_one, mul_neg, Complex.neg_re]
  rw [e, integral_neg] at h
  linarith

/-- `X` and `Y` are dependent. -/
theorem circle_dependent {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    circleLaw t ≠ (circleLaw t).fst.prod (circleLaw t).snd := by
  have := prob_circleLaw h0.le h1
  have cf : ∀ m : ℤ, Continuous fun y : T1 => fourier m y := fun m => (fourier m).continuous
  -- both marginals are uniform
  have marg : ∀ (A : Set T1), MeasurableSet A →
      (circleLaw t).fst A = volume A ∧ (circleLaw t).snd A = volume A := by
    intro A hA
    have inner1 : ∀ x : T1, ∫ y : T1, dens t (x, y) = 1 := by
      intro x
      unfold dens chr
      have h := circle_marginal_integral 1 2 two_ne_zero (fourier 1 x) x
      have i : Integrable (fun y : T1 => t * (fourier 1 x * fourier 2 y).re) volume :=
        integrable_of_cont _ (continuous_const.mul
          (Complex.continuous_re.comp (continuous_const.mul (cf 2))))
      rw [integral_add (integrable_const _) i, integral_const_mul, h,
        integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    have inner2 : ∀ y : T1, ∫ x : T1, dens t (x, y) = 1 := by
      intro y
      unfold dens chr
      have h := circle_marginal_integral 2 1 one_ne_zero (fourier 2 y) y
      simp only [mul_comm (fourier 1 _)]
      have i : Integrable (fun x : T1 => t * (fourier 2 y * fourier 1 x).re) volume :=
        integrable_of_cont _ (continuous_const.mul
          (Complex.continuous_re.comp (continuous_const.mul (cf 1))))
      rw [integral_add (integrable_const _) i, integral_const_mul, h,
        integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    have m1 : ∀ x : T1, ∫⁻ y : T1, ENNReal.ofReal (dens t (x, y)) = 1 := by
      intro x
      have c : Continuous fun y : T1 => dens t (x, y) :=
        (continuous_dens t).comp (continuous_const.prodMk continuous_id)
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_cont _ c)
        (Filter.Eventually.of_forall fun y => dens_nonneg h0.le h1 _), inner1, ENNReal.ofReal_one]
    have m2 : ∀ y : T1, ∫⁻ x : T1, ENNReal.ofReal (dens t (x, y)) = 1 := by
      intro y
      have c : Continuous fun x : T1 => dens t (x, y) :=
        (continuous_dens t).comp (continuous_id.prodMk continuous_const)
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_cont _ c)
        (Filter.Eventually.of_forall fun x => dens_nonneg h0.le h1 _), inner2, ENNReal.ofReal_one]
    have meas := (continuous_dens t).measurable.ennreal_ofReal
    constructor
    · rw [Measure.fst_apply hA, ← Set.prod_univ, circleLaw,
        withDensity_apply _ (hA.prod MeasurableSet.univ), Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ meas.aemeasurable]
      simp only [m1, lintegral_const, Measure.restrict_apply_univ, one_mul]
    · rw [Measure.snd_apply hA, ← Set.univ_prod, circleLaw,
        withDensity_apply _ (MeasurableSet.univ.prod hA), Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ meas.aemeasurable]
      simp only [m2, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have f : (circleLaw t).fst = volume := Measure.ext fun A hA => (marg A hA).1
  have s : (circleLaw t).snd = volume := Measure.ext fun A hA => (marg A hA).2
  rw [f, s, ← Measure.volume_eq_prod]
  intro h
  have a : ∫ z, (chr z).re ∂(circleLaw t) = t / 2 := by
    rw [integral_circleLaw h0.le h1]
    have e : (fun z => dens t z * (chr z).re)
        = fun z => (chr (z + 0)).re + t * ((chr (z + 0)).re * (chr (z + 0)).re) := by
      funext z; unfold dens; rw [add_zero]; ring
    have c : Continuous fun z : T1 × T1 => (chr (z + 0)).re :=
      Complex.continuous_re.comp (continuous_chr.comp (continuous_id.add continuous_const))
    have i1 : Integrable (fun z : T1 × T1 => (chr (z + 0)).re) volume := integrable_of_cont _ c
    have i2 : Integrable (fun z : T1 × T1 => t * ((chr (z + 0)).re * (chr (z + 0)).re)) volume :=
      integrable_of_cont _ (continuous_const.mul (c.mul c))
    rw [e, integral_add i1 i2, integral_const_mul,
      integral_one, integral_two, chr_mul_conj, Complex.one_re]
    ring
  have b : ∫ z : T1 × T1, (chr z).re = 0 := by
    have := integral_one 0
    simpa using this
  rw [h, b] at a
  linarith

/-! ## The contribution of one centre, `N = 3`, `k = 1` -/

/-- `+1` if `u < v`, else `-1`. -/
noncomputable def sig (u v : ℝ) : ℝ := if u < v then 1 else -1

/-- Both X-distances below both Y-distances, or the reverse. -/
def Bev (a b : Fin 2 → ℝ) : Prop := max (a 0) (a 1) < min (b 0) (b 1) ∨
  max (b 0) (b 1) < min (a 0) (a 1)

/-- `F₂` of PROOF.md 6b. -/
noncomputable def F2 (a b : Fin 2 → ℝ) : ℝ := sig (a 0) (a 1) * sig (b 0) (b 1) / 2

/-- `F₁` of PROOF.md 6b. -/
noncomputable def F1 (a b : Fin 2 → ℝ) : ℝ := by
  classical exact F2 a b * (1 - if Bev a b then 1 else 0)

/-- The centre's contribution to the first estimator. -/
noncomputable def W1 (a b : Fin 2 → ℝ) : ℝ :=
  psi 1 + psi 3 - (psi (nX 1 a b + 1) + psi (nY 1 a b + 1))

/-- The centre's contribution to the second estimator. -/
noncomputable def W2 (a b : Fin 2 → ℝ) : ℝ :=
  psi 1 - 1 + psi 3 - (psi (mX 1 a b) + psi (mY 1 a b))

lemma card_two (p : Fin 2 → Prop) [DecidablePred p] :
    #{j | p j} = (if p 0 then 1 else 0) + if p 1 then 1 else 0 := by
  rw [card_filter, Fin.sum_univ_two]

lemma kth_two (d : Fin 2 → ℝ) : kth 1 d = min (d 0) (d 1) := by
  refine le_antisymm ?_ ?_
  · rw [kth_le_iff le_rfl one_le_two, card_two]
    rcases le_total (d 0) (d 1) with h | h
    · rw [min_eq_left h, if_pos le_rfl]; omega
    · rw [min_eq_right h, if_pos (le_refl (d 1))]; omega
  · obtain ⟨p, hp⟩ := exists_eq_kth (k := 1) le_rfl one_le_two d
    rw [← hp]
    fin_cases p
    exacts [min_le_left _ _, min_le_right _ _]

lemma psi_vals : psi 2 = psi 1 + 1 ∧ psi 3 = psi 1 + 3 / 2 := by
  have h1 := psi_succ 0
  have h2 := psi_succ 1
  have h3 := psi_succ 2
  simp only [H, sum_range_succ, sum_range_zero] at h1 h2 h3
  norm_num at h1 h2 h3
  constructor <;> linarith

/-- The table of PROOF.md section 5: `W1 = F1` and `W2 = F2` when the four distances differ. -/
lemma W_eq (a b : Fin 2 → ℝ) (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1) (h00 : a 0 ≠ b 0)
    (h01 : a 0 ≠ b 1) (h10 : a 1 ≠ b 0) (h11 : a 1 ≠ b 1) :
    W1 a b = F1 a b ∧ W2 a b = F2 a b := by
  classical
  obtain ⟨p2, p3⟩ := psi_vals
  have key : ∀ p q : Fin 2, (∀ j, j = p ∨ j = q) → joint a b p < joint a b q →
      kth 1 (joint a b) = joint a b p ∧ maxOn (nbrs 1 a b) a = a p
        ∧ maxOn (nbrs 1 a b) b = b p := by
    intro p q hall hlt
    have e : kth 1 (joint a b) = joint a b p := by
      refine le_antisymm ?_ ?_
      · rw [kth_le_iff le_rfl one_le_two]
        exact card_pos.2 ⟨p, mem_filter.2 ⟨mem_univ _, le_rfl⟩⟩
      · obtain ⟨r, hr⟩ := exists_eq_kth (k := 1) le_rfl one_le_two (joint a b)
        rw [← hr]
        rcases hall r with rfl | rfl
        exacts [le_rfl, hlt.le]
    have n : nbrs 1 a b = {p} := by
      ext j
      simp only [nbrs, mem_filter, mem_univ, true_and, mem_singleton, e]
      refine ⟨fun h => ?_, fun h => h ▸ le_rfl⟩
      rcases hall j with rfl | rfl
      exacts [rfl, absurd h (not_le.2 hlt)]
    refine ⟨e, ?_, ?_⟩ <;> · rw [n, maxOn, dite_eq_left (singleton_nonempty p), sup'_singleton]
  have hne : joint a b 0 ≠ joint a b 1 := by
    unfold joint
    rcases max_choice (a 0) (b 0) with h | h <;> rcases max_choice (a 1) (b 1) with h' | h' <;>
      rw [h, h']
    exacts [ha, h01, h10.symm, hb]
  have main : ∀ p : Fin 2, kth 1 (joint a b) = max (a p) (b p) → maxOn (nbrs 1 a b) a = a p →
      maxOn (nbrs 1 a b) b = b p → (∀ j, max (a p) (b p) ≤ max (a j) (b j)) →
        W1 a b = F1 a b ∧ W2 a b = F2 a b := by
    intro p e ex ey hmin
    unfold W1 W2 F1 F2 sig Bev nX nY mX mY
    rw [e, ex, ey]
    simp only [card_two, max_lt_iff, lt_min_iff]
    -- all 24 orders of the four distances
    rcases lt_or_gt_of_ne ha with c1 | c1 <;> rcases lt_or_gt_of_ne hb with c2 | c2 <;>
      rcases lt_or_gt_of_ne h00 with c3 | c3 <;> rcases lt_or_gt_of_ne h01 with c4 | c4 <;>
      rcases lt_or_gt_of_ne h10 with c5 | c5 <;> rcases lt_or_gt_of_ne h11 with c6 | c6 <;>
      (try (exfalso; linarith)) <;> fin_cases p <;> dsimp only at hmin ⊢ <;>
      (try (exfalso
            have m0 := hmin 0
            have m1 := hmin 1
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at m0 m1
            rcases max_cases (a 0) (b 0) with ⟨u, u'⟩ | ⟨u, u'⟩ <;>
              rcases max_cases (a 1) (b 1) with ⟨v, v'⟩ | ⟨v, v'⟩ <;> linarith)) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, max_def, c1, c2, c3, c4, c5, c6, c1.le,
        c2.le, c3.le, c4.le, c5.le, c6.le, not_lt.2 c1.le, not_lt.2 c2.le, not_lt.2 c3.le,
        not_lt.2 c4.le, not_lt.2 c5.le, not_lt.2 c6.le, not_le.2 c1, not_le.2 c2, not_le.2 c3,
        not_le.2 c4, not_le.2 c5, not_le.2 c6, le_refl, lt_irrefl, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, or_self, or_true, true_or, or_false, false_or]
        <;> norm_num [p2, p3, c1, c2, c3, c4, c5, c6, c1.le, c2.le, c3.le, c4.le, c5.le, c6.le,
          not_lt.2 c1.le, not_lt.2 c2.le, not_lt.2 c3.le, not_lt.2 c4.le, not_lt.2 c5.le,
          not_lt.2 c6.le] <;> (try ring_nf) <;> (try exact ⟨trivial, trivial⟩)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨e, ex, ey⟩ := key 0 1 (by decide) h
    exact main 0 e ex ey fun j => by
      fin_cases j
      exacts [le_rfl, h.le]
  · obtain ⟨e, ex, ey⟩ := key 1 0 (by decide) h
    exact main 1 e ex ey fun j => by
      fin_cases j
      exacts [h.le, le_rfl]

/-! ## Bounded measurable functions, averaging and oddness -/

lemma integrable_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma integral_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {φ : X → Y} (mp : MeasurePreserving φ μ ν) {f : Y → ℝ} (hf : Measurable f) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]

lemma integral_avg {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X}
    (mp : MeasurePreserving φ μ μ) {f k : X → ℝ} (hf : Measurable f) (i : Integrable f μ)
    (h : ∀ x, (f x + f (φ x)) / 2 = k x) : ∫ x, f x ∂μ = ∫ x, k x ∂μ := by
  have j : Integrable (fun x => f (φ x)) μ := mp.integrable_comp_of_integrable i
  have e : k = fun x => (f x + f (φ x)) / 2 := funext fun x => (h x).symm
  rw [e, integral_div, integral_add i j, integral_mp mp hf]
  ring

lemma integral_odd {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X}
    (mp : MeasurePreserving φ μ μ) {f : X → ℝ} (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, f (φ x) = -f x) : ∫ x, f x ∂μ = 0 := by
  have e := integral_mp mp hf
  rw [integral_congr_ae h, integral_neg] at e
  linarith

/-! ## The circle folded onto `[0,1]` -/

lemma exists_rep (x : T1) : ∃ a : ℝ, (a : T1) = x ∧ |a| ≤ 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).2
  refine ⟨_, (AddCircle.equivIco (1 : ℝ) (-(1 / 2))).symm_apply_apply x, abs_le.2 ⟨h.1, ?_⟩⟩
  have := h.2
  linarith

lemma norm_rep {a : ℝ} (h : |a| ≤ 1 / 2) : ‖(a : T1)‖ = |a| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

lemma re_fourier (n : ℕ) (x : T1) : (fourier (n : ℤ) x).re = Real.cos (n * π * (2 * ‖x‖)) := by
  obtain ⟨a, rfl, h⟩ := exists_rep x
  rw [norm_rep h, fourier_coe_apply]
  have e : 2 * (π : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (a : ℂ) / ((1 : ℝ) : ℂ)
      = ((n * π * (2 * a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]
  rcases abs_choice a with h' | h' <;> rw [h']
  rw [show n * π * (2 * -a) = -(n * π * (2 * a)) by ring, Real.cos_neg]

noncomputable def fold (x : T1) : ℝ := 2 * ‖x‖

lemma measurable_fold : Measurable fold := measurable_norm.const_mul 2

lemma integral_fold (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ a, |g a| ≤ C) :
    ∫ x : T1, g (fold x) = ∫ a in (0 : ℝ)..1, g a := by
  have ii : ∀ (f : ℝ → ℝ), Measurable f → (∀ a, |f a| ≤ C) → ∀ u v : ℝ,
      IntervalIntegrable f volume u v := fun f hf h u v =>
    ⟨integrable_bdd hf C h, integrable_bdd hf C h⟩
  have m : Measurable fun a : ℝ => g (2 * |a|) := hg.comp (measurable_abs.const_mul 2)
  have i := ii _ m fun a => hC _
  rw [← AddCircle.intervalIntegral_preimage 1 (-(1 / 2)) (fun x => g (fold x))]
  have e : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e]
  have c : ∫ a in (-(1 / 2) : ℝ)..(1 / 2), g (fold (a : T1))
      = ∫ a in (-(1 / 2) : ℝ)..(1 / 2), g (2 * |a|) := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ha
    simp only [fold, norm_rep (abs_le.2 ha)]
  have left : ∫ a in (-(1 / 2) : ℝ)..0, g (2 * |a|) = ∫ a in (0 : ℝ)..(1 / 2), g (2 * |a|) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 / 2) fun a => g (2 * |a|)
    simpa only [abs_neg, neg_zero] using this.symm
  have right : ∫ a in (0 : ℝ)..(1 / 2), g (2 * |a|) = ∫ a in (0 : ℝ)..(1 / 2), g (2 * a) := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ha
    simp only [abs_of_nonneg ha.1]
  rw [c, ← intervalIntegral.integral_add_adjacent_intervals (i _ 0) (i 0 _), left, right,
    intervalIntegral.integral_comp_mul_left g two_ne_zero]
  norm_num
  ring

lemma mp_fold : MeasurePreserving fold volume unif := by
  refine ⟨measurable_fold, Measure.ext fun A hA => ?_⟩
  have : IsProbabilityMeasure (Measure.map fold volume) :=
    ⟨by rw [Measure.map_apply measurable_fold MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have h := integral_fold (A.indicator 1) (measurable_one.indicator hA) 1 fun a => by
    by_cases ha : a ∈ A <;> simp [ha]
  have l : ∫ x : T1, A.indicator (1 : ℝ → ℝ) (fold x) = (Measure.map fold volume).real A := by
    rw [← integral_map measurable_fold.aemeasurable
      (measurable_one.indicator hA).aestronglyMeasurable, integral_indicator_one hA]
  have r : ∫ a in (0 : ℝ)..1, A.indicator (1 : ℝ → ℝ) a = unif.real A := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact integral_indicator_one hA
  rw [l, r] at h
  exact (measureReal_eq_measureReal_iff).1 h

lemma unif_reflect : MeasurePreserving (fun a : ℝ => 1 - a) unif unif := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have e : (fun a : ℝ => 1 - a) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [e] at h
  exact h

/-! ## The mean over one centre -/

/-- A function of the two distance vectors, seen as a function of the two difference vectors. -/
noncomputable def Gu (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (u : (T1 × T1) × (T1 × T1)) : ℝ :=
  F ![‖u.1.1‖, ‖u.2.1‖] ![‖u.1.2‖, ‖u.2.2‖]

/-- The same as a function of `((α₁, α₂), (β₁, β₂))`. -/
noncomputable def Fv (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  F ![v.1.1, v.1.2] ![v.2.1, v.2.2]

lemma mp_reorder : MeasurePreserving
    (fun u : (T1 × T1) × (T1 × T1) => ((u.1.1, u.2.1), (u.1.2, u.2.2)))
    ((volume.prod volume).prod (volume.prod volume))
    ((volume.prod volume).prod (volume.prod volume)) := by
  have v : MeasurePreserving (id : T1 → T1) volume volume := MeasurePreserving.id _
  have inner := (measurePreserving_prodAssoc (volume : Measure T1) volume (volume : Measure T1)).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure T1))
      (ν := (volume : Measure T1))).prod v |>.comp
    ((measurePreserving_prodAssoc (volume : Measure T1) volume (volume : Measure T1)).symm _))
  exact ((measurePreserving_prodAssoc (volume : Measure T1) volume
      (volume.prod (volume : Measure T1))).symm _).comp
    ((v.prod inner).comp (measurePreserving_prodAssoc (volume : Measure T1) volume
      (volume.prod (volume : Measure T1))))

instance : (volume : Measure ((T1 × T1) × (T1 × T1))).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The hypotheses on the contribution used for the vanishing of its mean. -/
structure Sym (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  meas : Measurable (Fv F)
  bdd : ∀ a b, |F a b| ≤ 1
  scale : ∀ a0 a1 b0 b1, F ![2 * a0, 2 * a1] ![2 * b0, 2 * b1] = F ![a0, a1] ![b0, b1]
  swapY : ∀ a0 a1 b0 b1, b0 ≠ b1 → F ![a0, a1] ![b1, b0] = -F ![a0, a1] ![b0, b1]
  reflect : ∀ a0 a1 b0 b1, a0 ≠ a1 → b0 ≠ b1 →
    F ![1 - a0, 1 - a1] ![1 - b0, 1 - b1] = F ![a0, a1] ![b0, b1]

/-- The expansion in `t` of PROOF.md 6b: every term has mean zero. -/
lemma integral_Gu_weight (t : ℝ) {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} (S : Sym F) :
    ∫ u : (T1 × T1) × (T1 × T1),
      Gu F u * (1 + t ^ 2 / 2 * ((chr u.1).re + (chr u.2).re + (chr u.1 * conj (chr u.2)).re))
      = 0 := by
  set V : Measure ((T1 × T1) × (T1 × T1)) := volume with hV
  have hVp : V = (volume.prod volume).prod (volume.prod volume) := rfl
  have mG : Measurable (Gu F) := by
    have e : Gu F = fun u => Fv F ((‖u.1.1‖, ‖u.2.1‖), (‖u.1.2‖, ‖u.2.2‖)) := rfl
    rw [e]
    exact S.meas.comp (by fun_prop)
  have bG : ∀ u, |Gu F u| ≤ 1 := fun u => S.bdd _ _
  -- negating one coordinate
  have v : MeasurePreserving (id : T1 → T1) volume volume := MeasurePreserving.id _
  have n : MeasurePreserving (Neg.neg : T1 → T1) volume volume := Measure.measurePreserving_neg _
  have n1 : MeasurePreserving (fun u : (T1 × T1) × (T1 × T1) => ((-u.1.1, u.1.2), u.2)) V V :=
    (n.prod v).prod (MeasurePreserving.id (volume.prod volume))
  have n2 : MeasurePreserving (fun u : (T1 × T1) × (T1 × T1) => ((u.1.1, -u.1.2), u.2)) V V :=
    (v.prod n).prod (MeasurePreserving.id (volume.prod volume))
  have n3 : MeasurePreserving (fun u : (T1 × T1) × (T1 × T1) => (u.1, (-u.2.1, u.2.2))) V V :=
    (MeasurePreserving.id (volume.prod volume)).prod (n.prod v)
  have G1 : ∀ u : (T1 × T1) × (T1 × T1), Gu F ((-u.1.1, u.1.2), u.2) = Gu F u := fun u => by
    simp [Gu]
  have G2 : ∀ u : (T1 × T1) × (T1 × T1), Gu F ((u.1.1, -u.1.2), u.2) = Gu F u := fun u => by
    simp [Gu]
  have G3 : ∀ u : (T1 × T1) × (T1 × T1), Gu F (u.1, (-u.2.1, u.2.2)) = Gu F u := fun u => by
    simp [Gu]
  have fneg : ∀ (m : ℤ) (x : T1), fourier m (-x) = conj (fourier m x) := fun m x => by
    rw [← fourier_neg, fourier_apply, fourier_apply, smul_neg, neg_smul]
  set c : T1 → ℝ := fun x => (fourier 1 x).re with hc
  set d : T1 → ℝ := fun x => (fourier 2 x).re with hd
  have mA : Continuous fun x : T1 => fourier 1 x := (fourier 1).continuous
  have mB : Continuous fun x : T1 => fourier 2 x := (fourier 2).continuous
  have mc : Measurable c := (Complex.continuous_re.comp mA).measurable
  have md : Measurable d := (Complex.continuous_re.comp mB).measurable
  have nA : ∀ x : T1, ‖fourier 1 x‖ = 1 := fun x => by rw [fourier_apply, Circle.norm_coe]
  have nB : ∀ x : T1, ‖fourier 2 x‖ = 1 := fun x => by rw [fourier_apply, Circle.norm_coe]
  have bc : ∀ x, |c x| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (nA x).le
  have bd : ∀ x, |d x| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (nB x).le
  -- integrability of `Gu` times a bounded weight
  have ig : ∀ g : (T1 × T1) × (T1 × T1) → ℝ, Measurable g → (∀ u, |g u| ≤ 1) →
      Integrable (fun u => Gu F u * g u) V := fun g mg bg =>
    integrable_bdd (mG.mul mg) 1 fun u => by
      rw [abs_mul]
      exact mul_le_one₀ (bG u) (abs_nonneg _) (bg u)
  have mr1 : Measurable fun u : (T1 × T1) × (T1 × T1) => (chr u.1).re :=
    (Complex.continuous_re.comp (continuous_chr.comp continuous_fst)).measurable
  have mr2 : Measurable fun u : (T1 × T1) × (T1 × T1) => (chr u.2).re :=
    (Complex.continuous_re.comp (continuous_chr.comp continuous_snd)).measurable
  have mx : Measurable fun u : (T1 × T1) × (T1 × T1) => (chr u.1 * conj (chr u.2)).re :=
    (Complex.continuous_re.comp ((continuous_chr.comp continuous_fst).mul
      (Complex.continuous_conj.comp (continuous_chr.comp continuous_snd)))).measurable
  have br1 : ∀ u : (T1 × T1) × (T1 × T1), |(chr u.1).re| ≤ 1 := fun u => abs_re_chr _
  have br2 : ∀ u : (T1 × T1) × (T1 × T1), |(chr u.2).re| ≤ 1 := fun u => abs_re_chr _
  have bx : ∀ u : (T1 × T1) × (T1 × T1), |(chr u.1 * conj (chr u.2)).re| ≤ 1 := fun u =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, norm_chr, norm_chr, mul_one])
  have m1 : Measurable fun u : (T1 × T1) × (T1 × T1) => c u.1.1 * d u.1.2 :=
    (mc.comp (by fun_prop)).mul (md.comp (by fun_prop))
  have m2 : Measurable fun u : (T1 × T1) × (T1 × T1) => c u.2.1 * d u.2.2 :=
    (mc.comp (by fun_prop)).mul (md.comp (by fun_prop))
  have b1 : ∀ u : (T1 × T1) × (T1 × T1), |c u.1.1 * d u.1.2| ≤ 1 := fun u => by
    rw [abs_mul]; exact mul_le_one₀ (bc _) (abs_nonneg _) (bd _)
  have b2 : ∀ u : (T1 × T1) × (T1 × T1), |c u.2.1 * d u.2.2| ≤ 1 := fun u => by
    rw [abs_mul]; exact mul_le_one₀ (bc _) (abs_nonneg _) (bd _)
  -- the two terms with the centre
  have T1' : ∫ u, Gu F u * (chr u.1).re ∂V = ∫ u, Gu F u * (c u.1.1 * d u.1.2) ∂V := by
    refine integral_avg n1 (mG.mul mr1) (ig _ mr1 br1) fun u => ?_
    simp only [G1, chr, fneg, hc, hd, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have T2' : ∫ u, Gu F u * (chr u.2).re ∂V = ∫ u, Gu F u * (c u.2.1 * d u.2.2) ∂V := by
    refine integral_avg n3 (mG.mul mr2) (ig _ mr2 br2) fun u => ?_
    simp only [G3, chr, fneg, hc, hd, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- the cross term, averaged over one sign at a time
  have mk1 : Measurable fun u : (T1 × T1) × (T1 × T1) =>
      c u.1.1 * (fourier 2 u.1.2 * conj (chr u.2)).re :=
    (mc.comp (by fun_prop)).mul (Complex.continuous_re.comp
      ((mB.comp (continuous_snd.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (continuous_chr.comp continuous_snd)))).measurable
  have mk2 : Measurable fun u : (T1 × T1) × (T1 × T1) =>
      c u.1.1 * d u.1.2 * (chr u.2).re :=
    ((mc.comp (by fun_prop)).mul (md.comp (by fun_prop))).mul mr2
  have bk1 : ∀ u : (T1 × T1) × (T1 × T1),
      |c u.1.1 * (fourier 2 u.1.2 * conj (chr u.2)).re| ≤ 1 := fun u => by
    rw [abs_mul]
    refine mul_le_one₀ (bc _) (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_conj, norm_chr, nB, mul_one]
  have bk2 : ∀ u : (T1 × T1) × (T1 × T1), |c u.1.1 * d u.1.2 * (chr u.2).re| ≤ 1 := fun u => by
    rw [abs_mul]; exact mul_le_one₀ (b1 u) (abs_nonneg _) (br2 u)
  have X1 : ∫ u, Gu F u * (chr u.1 * conj (chr u.2)).re ∂V
      = ∫ u, Gu F u * (c u.1.1 * (fourier 2 u.1.2 * conj (chr u.2)).re) ∂V := by
    refine integral_avg n1 (mG.mul mx) (ig _ mx bx) fun u => ?_
    simp only [G1]
    simp only [chr, fneg, hc, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have X2 : ∫ u, Gu F u * (c u.1.1 * (fourier 2 u.1.2 * conj (chr u.2)).re) ∂V
      = ∫ u, Gu F u * (c u.1.1 * d u.1.2 * (chr u.2).re) ∂V := by
    refine integral_avg n2 (mG.mul mk1) (ig _ mk1 bk1) fun u => ?_
    simp only [G2]
    simp only [chr, fneg, hd, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have X3 : ∫ u, Gu F u * (c u.1.1 * d u.1.2 * (chr u.2).re) ∂V
      = ∫ u, Gu F u * ((c u.1.1 * d u.1.2) * (c u.2.1 * d u.2.2)) ∂V := by
    refine integral_avg n3 (mG.mul mk2) (ig _ mk2 bk2) fun u => ?_
    simp only [G3]
    simp only [chr, fneg, hc, hd, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- fold each coordinate onto `[0,1]`
  set U2 : Measure (ℝ × ℝ) := unif.prod unif with hU2
  set U : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := U2.prod U2 with hU
  set Φ : (T1 × T1) × (T1 × T1) → (ℝ × ℝ) × (ℝ × ℝ) := fun u =>
    ((fold u.1.1, fold u.2.1), (fold u.1.2, fold u.2.2)) with hΦ
  have mpΦ : MeasurePreserving Φ V U :=
    ((mp_fold.prod mp_fold).prod (mp_fold.prod mp_fold)).comp mp_reorder
  have GΦ : ∀ u, Gu F u = Fv F (Φ u) := fun u => (S.scale _ _ _ _).symm
  have cΦ : ∀ x : T1, c x = Real.cos (π * fold x) := fun x => by
    have := re_fourier 1 x
    simpa [hc, fold] using this
  have dΦ : ∀ x : T1, d x = Real.cos (2 * π * fold x) := fun x => by
    have := re_fourier 2 x
    simpa [hd, fold] using this
  set k1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun v => Real.cos (π * v.1.1) * Real.cos (2 * π * v.2.1)
    with hk1
  set k2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun v => Real.cos (π * v.1.2) * Real.cos (2 * π * v.2.2)
    with hk2
  have mk : Measurable k1 ∧ Measurable k2 := by
    constructor <;> (simp only [hk1, hk2]; fun_prop)
  have push : ∀ h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable h →
      ∫ u, Fv F (Φ u) * h (Φ u) ∂V = ∫ v, Fv F v * h v ∂U := fun h mh =>
    integral_mp mpΦ (S.meas.mul mh)
  have P0 : ∫ u, Gu F u ∂V = ∫ v, Fv F v ∂U := by
    rw [← integral_mp mpΦ S.meas]
    simp only [GΦ]
  have P1 : ∫ u, Gu F u * (c u.1.1 * d u.1.2) ∂V = ∫ v, Fv F v * k1 v ∂U := by
    rw [← push k1 mk.1]
    simp only [GΦ, cΦ, dΦ, hk1, hΦ]
  have P2 : ∫ u, Gu F u * (c u.2.1 * d u.2.2) ∂V = ∫ v, Fv F v * k2 v ∂U := by
    rw [← push k2 mk.2]
    simp only [GΦ, cΦ, dΦ, hk2, hΦ]
  have P3 : ∫ u, Gu F u * ((c u.1.1 * d u.1.2) * (c u.2.1 * d u.2.2)) ∂V
      = ∫ v, Fv F v * (k1 v * k2 v) ∂U := by
    rw [← push (fun v => k1 v * k2 v) (mk.1.mul mk.2)]
    simp only [GΦ, cΦ, dΦ, hk1, hk2, hΦ]
  -- almost surely the two points differ in both coordinates
  have ne : ∀ᵐ p ∂U2, p.1 ≠ p.2 := by
    have m : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [hU2, Measure.ae_prod_iff_ae_ae m]
    refine Filter.Eventually.of_forall fun x => ?_
    have : NullSingletonClass unif := by unfold unif; infer_instance
    filter_upwards [Measure.ae_ne unif x] with y hy
    exact Ne.symm hy
  have neA : ∀ᵐ w ∂U, w.1.1 ≠ w.1.2 := by
    rw [hU]; exact Measure.quasiMeasurePreserving_fst.ae ne
  have neB : ∀ᵐ w ∂U, w.2.1 ≠ w.2.2 := by
    rw [hU]; exact Measure.quasiMeasurePreserving_snd.ae ne
  -- exchanging the two Y-values kills the constant and the cross term
  have sw : MeasurePreserving (Prod.map id Prod.swap) U U :=
    (MeasurePreserving.id U2).prod Measure.measurePreserving_swap
  have Z0 : ∫ v, Fv F v ∂U = 0 := by
    refine integral_odd sw S.meas ?_
    filter_upwards [neB] with w hw
    exact S.swapY _ _ _ _ hw
  have Z3 : ∫ v, Fv F v * (k1 v * k2 v) ∂U = 0 := by
    refine integral_odd sw (S.meas.mul (mk.1.mul mk.2)) ?_
    filter_upwards [neB] with w hw
    have e : Fv F (Prod.map id Prod.swap w) = -Fv F w := S.swapY _ _ _ _ hw
    rw [e]
    simp only [hk1, hk2, Prod.map_fst, Prod.map_snd, id_eq, Prod.fst_swap, Prod.snd_swap]
    ring
  -- reflecting all four values kills the two terms with the centre
  set ρ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun v =>
    ((1 - v.1.1, 1 - v.1.2), (1 - v.2.1, 1 - v.2.2)) with hρ
  have mpρ : MeasurePreserving ρ U U :=
    (unif_reflect.prod unif_reflect).prod (unif_reflect.prod unif_reflect)
  have r1 : ∀ x : ℝ, Real.cos (π * (1 - x)) = -Real.cos (π * x) := fun x => by
    rw [mul_sub, mul_one, Real.cos_pi_sub]
  have r2 : ∀ x : ℝ, Real.cos (2 * π * (1 - x)) = Real.cos (2 * π * x) := fun x => by
    rw [mul_sub, mul_one, Real.cos_two_pi_sub]
  have Z1 : ∫ v, Fv F v * k1 v ∂U = 0 := by
    refine integral_odd mpρ (S.meas.mul mk.1) ?_
    filter_upwards [neA, neB] with w ha hb
    have e : Fv F (ρ w) = Fv F w := S.reflect _ _ _ _ ha hb
    rw [e]
    simp only [hk1, hρ, r1, r2]
    ring
  have Z2 : ∫ v, Fv F v * k2 v ∂U = 0 := by
    refine integral_odd mpρ (S.meas.mul mk.2) ?_
    filter_upwards [neA, neB] with w ha hb
    have e : Fv F (ρ w) = Fv F w := S.reflect _ _ _ _ ha hb
    rw [e]
    simp only [hk2, hρ, r1, r2]
    ring
  have i0 : Integrable (Gu F) V := integrable_bdd mG 1 bG
  have i1 := ig _ mr1 br1
  have i2 := ig _ mr2 br2
  have i3 := ig _ mx bx
  have split : (fun u : (T1 × T1) × (T1 × T1) =>
      Gu F u * (1 + t ^ 2 / 2 * ((chr u.1).re + (chr u.2).re + (chr u.1 * conj (chr u.2)).re)))
      = fun u => Gu F u + t ^ 2 / 2 * (Gu F u * (chr u.1).re + Gu F u * (chr u.2).re
          + Gu F u * (chr u.1 * conj (chr u.2)).re) := by
    funext u; ring
  rw [split, integral_add i0 (((i1.fun_add i2).fun_add i3).const_mul _), integral_const_mul,
    integral_add (i1.fun_add i2) i3, integral_add i1 i2, T1', T2', X1, X2, X3, P0, P1, P2, P3,
    Z0, Z1, Z2, Z3]
  ring

/-! ## The mean of one centre's contribution under the law -/

lemma integral_centre_law {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} (S : Sym F) (i : Fin (2 + 1)) :
    ∫ s, F (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i)
      ∂(Measure.pi fun _ : Fin (2 + 1) => circleLaw t) = 0 := by
  have := prob_circleLaw h0 h1
  set ρ := circleLaw t with hρ
  set K : (T1 × T1) × ((T1 × T1) × (T1 × T1)) → ℝ :=
    fun q => Gu F (q.2.1 - q.1, q.2.2 - q.1) with hK
  have mG : Measurable (Gu F) := by
    have e : Gu F = fun u => Fv F ((‖u.1.1‖, ‖u.2.1‖), (‖u.1.2‖, ‖u.2.2‖)) := rfl
    rw [e]
    exact S.meas.comp (by fun_prop)
  have bG : ∀ u, |Gu F u| ≤ 1 := fun u => S.bdd _ _
  have mK : Measurable K := mG.comp (by fun_prop)
  have mp : MeasurePreserving
      (Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 => T1 × T1)
        ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 + 1) => T1 × T1) i)
      (Measure.pi fun _ : Fin (2 + 1) => ρ) (ρ.prod (ρ.prod ρ)) :=
    ((MeasurePreserving.id ρ).prod (measurePreserving_piFinTwo fun _ : Fin 2 => ρ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (2 + 1) => ρ) i)
  have e1 : (fun s : Fin (2 + 1) → T1 × T1 =>
      F (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i))
      = fun s => K ((Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 => T1 × T1)
        ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 + 1) => T1 × T1) i) s) := by
    funext s
    have a : dist' (fun l => (s l).1) i
        = ![‖(s (i.succAbove 0)).1 - (s i).1‖, ‖(s (i.succAbove 1)).1 - (s i).1‖] := by
      funext j; fin_cases j <;> rfl
    have b : dist' (fun l => (s l).2) i
        = ![‖(s (i.succAbove 0)).2 - (s i).2‖, ‖(s (i.succAbove 1)).2 - (s i).2‖] := by
      funext j; fin_cases j <;> rfl
    rw [a, b]
    rfl
  rw [e1, integral_mp mp mK]
  have md : Measurable fun z : T1 × T1 => ENNReal.ofReal (dens t z) :=
    (continuous_dens t).measurable.ennreal_ofReal
  have law : ρ.prod (ρ.prod ρ) = (volume.prod (volume.prod volume)).withDensity
      fun q : (T1 × T1) × ((T1 × T1) × (T1 × T1)) => ENNReal.ofReal (dens t q.1)
        * (ENNReal.ofReal (dens t q.2.1) * ENNReal.ofReal (dens t q.2.2)) := by
    have two : ρ.prod ρ = (volume.prod volume).withDensity fun w : (T1 × T1) × (T1 × T1) =>
        ENNReal.ofReal (dens t w.1) * ENNReal.ofReal (dens t w.2) := prod_withDensity md md
    rw [two, hρ, circleLaw]
    exact prod_withDensity md ((md.comp measurable_fst).mul (md.comp measurable_snd))
  set D : (T1 × T1) × ((T1 × T1) × (T1 × T1)) → ℝ :=
    fun q => dens t q.1 * (dens t q.2.1 * dens t q.2.2) with hD
  have cD : Continuous D :=
    ((continuous_dens t).comp continuous_fst).mul
      (((continuous_dens t).comp (continuous_fst.comp continuous_snd)).mul
        ((continuous_dens t).comp (continuous_snd.comp continuous_snd)))
  have dn : ∀ z, 0 ≤ dens t z := dens_nonneg h0 h1
  have d2 : ∀ z, |dens t z| ≤ 2 := fun z => by
    have a := abs_le.1 (abs_re_chr z)
    rw [abs_of_nonneg (dn z)]
    unfold dens
    nlinarith
  have bDK : ∀ q, |D q * K q| ≤ 2 * (2 * 2) * 1 := fun q => by
    rw [abs_mul, hD]
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (d2 _) (mul_le_mul (d2 _) (d2 _) (abs_nonneg _) zero_le_two)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two) (bG _) (abs_nonneg _) (by norm_num)
  have e2 : ∫ q, K q ∂(ρ.prod (ρ.prod ρ)) = ∫ q, D q * K q ∂(volume.prod (volume.prod volume)) := by
    rw [law, integral_withDensity_eq_integral_toReal_smul
      (by have := continuous_dens t; fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hD, ENNReal.toReal_mul, ENNReal.toReal_ofReal (dn _), smul_eq_mul]
  have iDK : Integrable (fun q => D q * K q) (volume.prod (volume.prod volume)) :=
    integrable_bdd (cD.measurable.mul mK) _ bDK
  have W : (volume.prod volume : Measure ((T1 × T1) × (T1 × T1))) = volume := rfl
  rw [e2, integral_prod _ iDK, W]
  set f : (T1 × T1) → (T1 × T1) × (T1 × T1) → ℝ :=
    fun z u => dens t z * (dens t (u.1 + z) * dens t (u.2 + z)) * Gu F u with hf
  have shift : ∀ z : T1 × T1, ∫ w : (T1 × T1) × (T1 × T1), D (z, w) * K (z, w)
      = ∫ u, f z u := by
    intro z
    rw [← integral_add_right_eq_self (μ := (volume : Measure ((T1 × T1) × (T1 × T1))))
      (fun w => D (z, w) * K (z, w)) (z, z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [hD, hK, hf, Prod.fst_add, Prod.snd_add, add_sub_cancel_right, Prod.mk.eta]
  simp only [shift]
  have mf : Measurable (Function.uncurry f) := by
    have c : Continuous fun p : (T1 × T1) × ((T1 × T1) × (T1 × T1)) =>
        dens t p.1 * (dens t (p.2.1 + p.1) * dens t (p.2.2 + p.1)) :=
      ((continuous_dens t).comp continuous_fst).mul
        (((continuous_dens t).comp ((continuous_fst.comp continuous_snd).add continuous_fst)).mul
          ((continuous_dens t).comp ((continuous_snd.comp continuous_snd).add continuous_fst)))
    exact c.measurable.mul (mG.comp measurable_snd)
  have iff' : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine integrable_bdd mf (2 * (2 * 2) * 1) fun p => ?_
    simp only [Function.uncurry, hf, abs_mul]
    exact mul_le_mul (mul_le_mul (d2 _) (mul_le_mul (d2 _) (d2 _) (abs_nonneg _) zero_le_two)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two) (bG _) (abs_nonneg _) (by norm_num)
  rw [integral_integral_swap iff']
  have centre : ∀ u : (T1 × T1) × (T1 × T1), ∫ z, f z u = Gu F u
      * (1 + t ^ 2 / 2 * ((chr u.1).re + (chr u.2).re + (chr u.1 * conj (chr u.2)).re)) := by
    intro u
    rw [← integral_centre t u.1 u.2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hf, add_comm z]
    ring
  simp only [centre]
  exact integral_Gu_weight t S

/-! ## The two tables satisfy the symmetries -/

lemma measurable_sig {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => sig (f x) (g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

lemma abs_sig (u v : ℝ) : |sig u v| = 1 := by
  unfold sig; split_ifs <;> simp

lemma sig_swap {u v : ℝ} (h : u ≠ v) : sig v u = -sig u v := by
  unfold sig
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_pos h, if_neg h.le.not_gt]
  · rw [if_pos h, if_neg h.le.not_gt, neg_neg]

lemma sig_reflect {u v : ℝ} (h : u ≠ v) : sig (1 - u) (1 - v) = -sig u v := by
  have e : sig (1 - u) (1 - v) = sig v u := by
    unfold sig; simp only [sub_lt_sub_iff_left]
  rw [e, sig_swap h]

lemma sig_scale (u v : ℝ) : sig (2 * u) (2 * v) = sig u v := by
  unfold sig; simp only [mul_lt_mul_iff_right₀ (two_pos (α := ℝ))]

lemma bev_iff (a0 a1 b0 b1 : ℝ) : Bev ![a0, a1] ![b0, b1]
    ↔ (a0 < b0 ∧ a0 < b1 ∧ a1 < b0 ∧ a1 < b1) ∨ (b0 < a0 ∧ b0 < a1 ∧ b1 < a0 ∧ b1 < a1) := by
  simp only [Bev, Matrix.cons_val_zero, Matrix.cons_val_one, max_lt_iff, lt_min_iff]
  tauto

lemma sym_F2 : Sym F2 where
  meas := by
    have e : Fv F2 = fun v => sig v.1.1 v.1.2 * sig v.2.1 v.2.2 / 2 := rfl
    rw [e]
    exact ((measurable_sig (by fun_prop) (by fun_prop)).mul
      (measurable_sig (by fun_prop) (by fun_prop))).div_const 2
  bdd a b := by
    unfold F2
    rw [abs_div, abs_mul, abs_sig, abs_sig]
    norm_num
  scale a0 a1 b0 b1 := by
    simp only [F2, Matrix.cons_val_zero, Matrix.cons_val_one, sig_scale]
  swapY a0 a1 b0 b1 h := by
    simp only [F2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sig_swap h]
    ring
  reflect a0 a1 b0 b1 ha hb := by
    simp only [F2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sig_reflect ha, sig_reflect hb]
    ring

lemma sym_F1 : Sym F1 := by
  classical
  have S := sym_F2
  have e : ∀ a b, F1 a b = F2 a b * (1 - if Bev a b then 1 else 0) := fun a b => by
    unfold F1; congr
  have inv : ∀ a b a' b' : Fin 2 → ℝ, (Bev a' b' ↔ Bev a b) →
      (1 - if Bev a' b' then (1 : ℝ) else 0) = 1 - if Bev a b then 1 else 0 := fun a b a' b' h => by
    simp only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have m : MeasurableSet {v : (ℝ × ℝ) × (ℝ × ℝ) | Bev ![v.1.1, v.1.2] ![v.2.1, v.2.2]} := by
      have a : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1 := by fun_prop
      have b : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.2 := by fun_prop
      have c : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.2.1 := by fun_prop
      have d : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.2.2 := by fun_prop
      exact (measurableSet_lt (a.max b) (c.min d)).union (measurableSet_lt (c.max d) (a.min b))
    have h : Fv F1 = fun v => Fv F2 v
        * (1 - if Bev ![v.1.1, v.1.2] ![v.2.1, v.2.2] then 1 else 0) := funext fun v => e _ _
    rw [h]
    exact S.meas.mul (measurable_const.sub (Measurable.ite m measurable_const measurable_const))
  · intro a b
    rw [e, abs_mul]
    refine mul_le_one₀ (S.bdd a b) (abs_nonneg _) ?_
    split_ifs <;> norm_num
  · intro a0 a1 b0 b1
    have h : Bev ![2 * a0, 2 * a1] ![2 * b0, 2 * b1] ↔ Bev ![a0, a1] ![b0, b1] := by
      simp only [bev_iff, mul_lt_mul_iff_right₀ (two_pos (α := ℝ))]
    rw [e, e, S.scale, inv _ _ _ _ h]
  · intro a0 a1 b0 b1 hb
    have h : Bev ![a0, a1] ![b1, b0] ↔ Bev ![a0, a1] ![b0, b1] := by
      simp only [bev_iff]; tauto
    rw [e, e, S.swapY _ _ _ _ hb, inv _ _ _ _ h, neg_mul]
  · intro a0 a1 b0 b1 ha hb
    have h : Bev ![1 - a0, 1 - a1] ![1 - b0, 1 - b1] ↔ Bev ![a0, a1] ![b0, b1] := by
      simp only [bev_iff, sub_lt_sub_iff_left]; tauto
    rw [e, e, S.reflect _ _ _ _ ha hb, inv _ _ _ _ h]

/-! ## PROOF.md 6b -/

lemma nullSpheres_circle : NullSpheres (volume : Measure T1) := by
  refine Filter.Eventually.of_forall fun c r => ?_
  have pt : ∀ x : T1, volume ({x} : Set T1) = 0 := fun x => by
    have h := AddCircle.volume_closedBall (1 : ℝ) (x := x) 0
    rw [Metric.closedBall_zero] at h
    simpa using h
  have sub : Metric.sphere c r ⊆ {(r : T1) + c} ∪ {((-r : ℝ) : T1) + c} := by
    intro y hy
    obtain ⟨a, ha, h⟩ := exists_rep (y - c)
    have hr : |a| = r := by
      rw [← norm_rep h, ha, ← dist_eq_norm]
      exact hy
    have y_eq : y = (a : T1) + c := by rw [ha, sub_add_cancel]
    rcases abs_choice a with h' | h'
    · left; rw [Set.mem_singleton_iff, y_eq, ← hr, h']
    · right; rw [Set.mem_singleton_iff, y_eq, ← hr, h', neg_neg]
  exact measure_mono_null sub (measure_union_null (pt _) (pt _))

/-- Independent uniform points on the two circles have no distance ties. (The statement of
`ae_noTies_of_nullSpheres` asks for vector spaces, so it is redone here.) -/
lemma ae_noTies_uniform (n : ℕ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure T1).prod (volume : Measure T1)),
      NoTies (fun i => (s i).1) fun i => (s i).2 := by
  set μ : Measure T1 := volume with hμ
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have md : ∀ (i : Fin (n + 1)) (j : Fin n),
      Measurable fun x : Fin (n + 1) → T1 => dist' x i j := fun i j => by
    unfold dist'; fun_prop
  have hQ : ∀ᵐ p ∂(P.prod P), NoTies p.1 p.2 := by
    unfold NoTies
    rw [ae_all_iff]
    intro i
    have hx : ∀ᵐ p ∂(P.prod P), Function.Injective (dist' p.1 i) :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae
        (ae_dist'_injective μ nullSpheres_circle i)
    have hy : ∀ᵐ p ∂(P.prod P), Function.Injective (dist' p.2 i) :=
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae
        (ae_dist'_injective μ nullSpheres_circle i)
    have hxy : ∀ᵐ p ∂(P.prod P), ∀ j l : Fin n, dist' p.1 i j ≠ dist' p.2 i l := by
      rw [ae_all_iff]
      intro j
      rw [ae_all_iff]
      intro l
      have hm : MeasurableSet {p : (Fin (n + 1) → T1) × (Fin (n + 1) → T1) |
          dist' p.1 i j = dist' p.2 i l} :=
        measurableSet_eq_fun ((md i j).comp measurable_fst) ((md i l).comp measurable_snd)
      have h0 : (P.prod P) {p | dist' p.1 i j = dist' p.2 i l} = 0 := by
        rw [Measure.prod_apply_symm hm]
        refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_)
        have := ae_dist'_ne_const μ nullSpheres_circle i j (dist' y i l)
        rw [ae_iff] at this
        simpa using this
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hx, hy, hxy] with p h1 h2 h3
    exact Function.Injective.sumElim h1 h2 h3
  exact (measurePreserving_arrowProdEquivProdArrow T1 T1 (Fin (n + 1)) (fun _ => μ)
    fun _ => μ).quasiMeasurePreserving.ae hQ

/-- Assumption T holds for the law of 6b. -/
theorem circle_noTies {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => circleLaw t),
      NoTies (fun i => (s i).1) fun i => (s i).2 := by
  have := prob_circleLaw h0 h1
  have ac : circleLaw t ≪ (volume : Measure T1).prod (volume : Measure T1) :=
    withDensity_absolutelyContinuous _ _
  exact (pi_const_ac _ _ ac (n + 1)).ae_le (ae_noTies_uniform n)

/-- **PROOF.md 6b.** The dependent law on the circle has `I1 = I2 = 0` at `N = 3`, `k = 1`. -/
theorem circle_means_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ s, ksg1 1 (fun i => (s i).1) (fun i => (s i).2)
        ∂(Measure.pi fun _ : Fin (2 + 1) => circleLaw t) = 0
    ∧ ∫ s, ksg2 1 (fun i => (s i).1) (fun i => (s i).2)
        ∂(Measure.pi fun _ : Fin (2 + 1) => circleLaw t) = 0 := by
  have := prob_circleLaw h0 h1
  set P := Measure.pi fun _ : Fin (2 + 1) => circleLaw t with hP
  -- almost surely each centre contributes its table value
  have table : ∀ᵐ s ∂P, ∀ i : Fin (2 + 1),
      W1 (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i)
          = F1 (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i)
        ∧ W2 (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i)
          = F2 (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i) := by
    filter_upwards [circle_noTies h0 h1 2] with s hs i
    have inj := hs i
    have ne : ∀ p q : Fin 2 ⊕ Fin 2, p ≠ q →
        Sum.elim (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i) p
          ≠ Sum.elim (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i) q :=
      fun p q h e => h (inj e)
    exact W_eq _ _ (ne (.inl 0) (.inl 1) (by decide)) (ne (.inr 0) (.inr 1) (by decide))
      (ne (.inl 0) (.inr 0) (by decide)) (ne (.inl 0) (.inr 1) (by decide))
      (ne (.inl 1) (.inr 0) (by decide)) (ne (.inl 1) (.inr 1) (by decide))
  have zero : ∀ F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ, Sym F →
      ∫ s, ((2 : ℕ) + 1 : ℝ)⁻¹ * ∑ i : Fin (2 + 1),
        F (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i) ∂P = 0 := by
    intro F S
    have m : ∀ i : Fin (2 + 1), Integrable (fun s : Fin (2 + 1) → T1 × T1 =>
        F (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i)) P := by
      intro i
      have e : (fun s : Fin (2 + 1) → T1 × T1 =>
          F (dist' (fun l => (s l).1) i) (dist' (fun l => (s l).2) i))
          = fun s => Fv F ((dist' (fun l => (s l).1) i 0, dist' (fun l => (s l).1) i 1),
              (dist' (fun l => (s l).2) i 0, dist' (fun l => (s l).2) i 1)) := by
        funext s
        have v : ∀ a : Fin 2 → ℝ, ![a 0, a 1] = a := fun a => by
          funext j; fin_cases j <;> rfl
        simp only [Fv, v]
      rw [e]
      refine integrable_bdd (S.meas.comp ?_) 1 fun s => S.bdd _ _
      unfold dist'
      fun_prop
    rw [integral_const_mul, integral_finsetSum _ fun i _ => m i,
      sum_eq_zero fun i _ => integral_centre_law h0 h1 S i, mul_zero]
  constructor
  · rw [← zero F1 sym_F1]
    refine integral_congr_ae ?_
    filter_upwards [table] with s hs
    rw [sum_congr rfl fun i (_ : i ∈ univ) => ((hs i).1).symm]
    unfold ksg1 W1
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.reduceAdd, Nat.cast_one]
    push_cast
    ring
  · rw [← zero F2 sym_F2]
    refine integral_congr_ae ?_
    filter_upwards [table] with s hs
    rw [sum_congr rfl fun i (_ : i ∈ univ) => ((hs i).2).symm]
    unfold ksg2 W2
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.reduceAdd, Nat.cast_one]
    push_cast
    ring

end SB10
