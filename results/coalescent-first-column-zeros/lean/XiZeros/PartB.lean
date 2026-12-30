/- Claim (B): for `Λ = x² μ` with `μ` symmetric, `a_i = 0` for every odd `i ≥ 5`. -/
import XiZeros.Lambda

open MeasureTheory Polynomial
open Set (Ioo)
open scoped ENNReal NNReal

namespace XiZeros
open Finset

/-- the generator at a single jump size `z` -/
noncomputable def Gz (z : ℝ) (f : ℝ[X]) : ℝ[X] :=
  X * f.comp (C (1 - z) * X + C z) + (1 - X) * f.comp (C (1 - z) * X) - f

lemma Gz_add (z : ℝ) (f g : ℝ[X]) : Gz z (f + g) = Gz z f + Gz z g := by
  simp only [Gz, add_comp]; ring

lemma Gz_C_mul (z c : ℝ) (f : ℝ[X]) : Gz z (C c * f) = C c * Gz z f := by
  simp only [Gz, mul_comp, C_comp]; ring

lemma Gz_coeff (z : ℝ) (k j : ℕ) : (Gz z (X ^ k)).coeff (j + 1)
    = (1 - z) ^ j * z ^ (k - j) * (k.choose j)
      + (if j + 1 = k then (1 - z) ^ k else 0) - (if j = k then (1 - z) ^ k else 0)
      - (if j + 1 = k then 1 else 0) := by
  have e1 : ((C (1 - z) * X + C z) ^ k).coeff j = (1 - z) ^ j * z ^ (k - j) * (k.choose j) := by
    rw [add_pow, finsetSum_coeff]
    have : ∀ m ∈ range (k + 1),
        ((C (1 - z) * X) ^ m * C z ^ (k - m) * (k.choose m : ℝ[X])).coeff j
        = if j = m then (1 - z) ^ m * z ^ (k - m) * (k.choose m) else 0 := by
      intro m _
      have : (C (1 - z) * X) ^ m * C z ^ (k - m) * (k.choose m : ℝ[X])
          = C ((1 - z) ^ m * z ^ (k - m) * (k.choose m)) * X ^ m := by
        rw [mul_pow, map_mul, map_mul, map_pow C (1 - z), map_pow C z, map_natCast]
        ring
      rw [this, coeff_C_mul_X_pow]
    rw [sum_congr rfl this, sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [mem_range] at h
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have e2 : (1 - X) * (C (1 - z) * X) ^ k
      = C ((1 - z) ^ k) * X ^ k - C ((1 - z) ^ k) * X ^ (k + 1) := by
    rw [mul_pow, ← map_pow, pow_succ]; ring
  unfold Gz
  rw [X_pow_comp, X_pow_comp, e2, coeff_sub, coeff_add, coeff_X_mul, e1, coeff_sub,
    coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_X_pow]
  simp only [Nat.add_right_cancel_iff]
  ring

lemma Gz_coeff_zero (z : ℝ) (k : ℕ) : (Gz z (X ^ k)).coeff 0 = 0 := by
  unfold Gz
  rw [coeff_sub, coeff_add, coeff_X_mul_zero, mul_coeff_zero, X_pow_comp, coeff_sub, coeff_one_zero,
    coeff_X_zero, coeff_X_pow, coeff_zero_eq_eval_zero, eval_pow, eval_mul, eval_X]
  cases k <;> simp

lemma Gz_natDegree (z : ℝ) (k : ℕ) : (Gz z (X ^ k)).natDegree < k + 2 := by
  refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [show k + 1 + j + 1 = (k + 1 + j) + 1 from rfl, Gz_coeff,
    Nat.choose_eq_zero_of_lt (by omega)]
  simp only [show ¬ (k + 1 + j + 1 = k) by omega, show ¬ (k + 1 + j = k) by omega, if_false]
  simp

/-- the generator of the block-counting chain acting on polynomials -/
noncomputable def Gop (q : ℕ → ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (basisMonomials ℝ).constr ℝ fun k => ∑ j ∈ range (k + 1), C (Qf q k j) * X ^ j

lemma Gop_X_pow (q : ℕ → ℕ → ℝ) (k : ℕ) :
    Gop q (X ^ k) = ∑ j ∈ range (k + 1), C (Qf q k j) * X ^ j := by
  have h := (basisMonomials ℝ).constr_basis ℝ
    (fun k => ∑ j ∈ range (k + 1), C (Qf q k j) * X ^ j) k
  rw [coe_basisMonomials] at h
  rw [X_pow_eq_monomial]
  exact h

lemma Gop_coeff_X_pow (q : ℕ → ℕ → ℝ) (k j : ℕ) :
    (Gop q (X ^ k)).coeff j = if j ≤ k then Qf q k j else 0 := by
  rw [Gop_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [Nat.lt_succ_iff]

variable {μ : Measure ℝ} (h : Good01 μ)
include h

lemma lam_xiOf (k : ℕ) :
    lam (xiOf μ h).q (k + 1) = ∫ z, (1 - (1 - z) ^ (k + 1) - (k + 1) * z * (1 - z) ^ k) ∂μ := by
  have e : ∀ z : ℝ, 1 - (1 - z) ^ (k + 1) - (k + 1) * z * (1 - z) ^ k
      = ∑ j ∈ Ico 1 (k + 1), ((k + 1).choose (k + 1 - j + 1) : ℝ)
          * (z ^ (k + 1 - j + 1) * (1 - z) ^ (j - 1)) := by
    intro z
    have hb := add_pow (1 - z) z (k + 1)
    rw [show 1 - z + z = 1 by ring, one_pow, sum_range_succ, sum_range_succ] at hb
    rw [sum_Ico_eq_sum_range, show k + 1 - 1 = k from rfl]
    have : ∀ m ∈ range k, ((k + 1).choose (k + 1 - (1 + m) + 1) : ℝ)
        * (z ^ (k + 1 - (1 + m) + 1) * (1 - z) ^ (1 + m - 1))
        = (1 - z) ^ m * z ^ (k + 1 - m) * ((k + 1).choose m : ℝ) := by
      intro m hm
      rw [mem_range] at hm
      rw [show k + 1 - (1 + m) + 1 = k + 1 - m by omega, show 1 + m - 1 = m by omega,
        Nat.choose_symm (by omega)]
      ring
    rw [sum_congr rfl this]
    rw [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self,
      show k + 1 - k = 1 by omega] at hb
    push_cast at hb
    linear_combination hb
  simp_rw [e]
  rw [integral_finsetSum]
  · unfold lam
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1),
      (xiOf μ h).q_zero _ (by omega), zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [xiOf_q μ h _ _ hj.2 hj.1, integral_const_mul]
    rfl
  · exact fun j _ => h.integrable (by fun_prop)

/-- Step 1 of (B) on monomials: the coefficients of `G X^k` are the integrals. -/
lemma gen_monomial (k j : ℕ) : Integrable (fun z => (Gz z (X ^ k)).coeff j) μ ∧
    ∫ z, (Gz z (X ^ k)).coeff j ∂μ = (Gop (xiOf μ h).q (X ^ k)).coeff j := by
  have q0 := (xiOf μ h).q_zero
  rw [Gop_coeff_X_pow]
  cases j with
  | zero =>
    simp only [Gz_coeff_zero, integrable_zero, integral_zero, true_and, Nat.zero_le, if_true]
    unfold Qf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [lam]
    · rw [if_pos hk, q0 k hk]
      exact ⟨integrable_zero _ _ _, rfl⟩
  | succ j =>
    simp only [Gz_coeff]
    refine ⟨h.integrable (by split_ifs <;> fun_prop), ?_⟩
    unfold Qf
    rcases lt_trichotomy (j + 1) k with hlt | rfl | hgt
    · rw [if_pos hlt.le, if_pos hlt, xiOf_q μ h k (j + 1) hlt (by omega), mom,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [show ¬ (j + 1 = k) by omega, show ¬ (j = k) by omega, if_false, add_zero,
        sub_zero]
      rw [show k - (j + 1) + 1 = k - j by omega,
        show j + 1 - 1 = j from rfl, show (k.choose (k - j)) = k.choose j from
          Nat.choose_symm (by omega)]
      ring
    · simp only [le_refl, lt_irrefl, if_true, if_false]
      rw [lam_xiOf h j, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [if_true, show ¬ (j = j + 1) by omega, if_false, sub_zero]
      rw [Nat.choose_succ_self_right, show j + 1 - j = 1 by omega]
      push_cast
      ring
    · rw [if_neg (show ¬ j + 1 ≤ k by omega)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.zero_apply, show ¬ (j + 1 = k) by omega, if_false, add_zero, sub_zero]
      by_cases hjk : j = k
      · subst hjk
        simp
      · rw [if_neg hjk, Nat.choose_eq_zero_of_lt (show k < j by omega)]
        simp

/-- `G f = ∫ [x f((1-z)x+z) + (1-x) f((1-z)x) - f(x)] μ(dz)` -/
lemma gen_eval (f : ℝ[X]) (t : ℝ) : Integrable (fun z => (Gz z f).eval t) μ ∧
    ∫ z, (Gz z f).eval t ∂μ = (Gop (xiOf μ h).q f).eval t := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Gz_add, eval_add, map_add]
    exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    have hm : Integrable (fun z => (Gz z (X ^ k)).eval t) μ ∧
        ∫ z, (Gz z (X ^ k)).eval t ∂μ = (Gop (xiOf μ h).q (X ^ k)).eval t := by
      have e : ∀ z, (Gz z (X ^ k)).eval t = ∑ j ∈ range (k + 2), (Gz z (X ^ k)).coeff j * t ^ j :=
        fun z => eval_eq_sum_range' (Gz_natDegree z k) t
      have hd : (Gop (xiOf μ h).q (X ^ k)).natDegree < k + 2 := by
        rw [Gop_X_pow]
        refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := k) _ _ fun j hj => ?_) (by omega)
        rw [mem_range] at hj
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      refine ⟨?_, ?_⟩
      · simp_rw [e]
        exact integrable_finsetSum _ fun j _ => (gen_monomial h k j).1.mul_const _
      · simp_rw [e]
        rw [integral_finsetSum _ fun j _ => (gen_monomial h k j).1.mul_const _,
          eval_eq_sum_range' hd]
        exact sum_congr rfl fun j _ => by rw [integral_mul_const, (gen_monomial h k j).2]
    have l : Gop (xiOf μ h).q (C c * X ^ k) = C c * Gop (xiOf μ h).q (X ^ k) := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    simp only [Gz_C_mul, l, eval_mul, eval_C]
    exact ⟨hm.1.const_mul c, by rw [integral_const_mul, hm.2]⟩

omit h in
/-- reflection `x ↦ 1 - x` -/
lemma Gz_reflect (z : ℝ) (f : ℝ[X]) : Gz z (f.comp (1 - X)) = (Gz z f).comp (1 - X) := by
  have e1 : (1 : ℝ[X]) - (C (1 - z) * X + C z) = C (1 - z) * (1 - X) := by
    simp only [map_sub, map_one]; ring
  have e2 : (1 : ℝ[X]) - C (1 - z) * X = C (1 - z) * (1 - X) + C z := by
    simp only [map_sub, map_one]; ring
  unfold Gz
  simp only [sub_comp, add_comp, mul_comp, X_comp, one_comp, comp_assoc, C_comp]
  rw [e1, e2, sub_sub_cancel]
  ring

lemma Gop_reflect (f : ℝ[X]) :
    Gop (xiOf μ h).q (f.comp (1 - X)) = (Gop (xiOf μ h).q f).comp (1 - X) := by
  refine Polynomial.funext fun t => ?_
  rw [eval_comp, ← (gen_eval h _ _).2, ← (gen_eval h _ _).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Gz_reflect, eval_comp]

omit h in
/-- the polynomial `p_i = ∑_k v_k x^k` built from row `i` of `U⁻¹` -/
noncomputable def pp_i (q : ℕ → ℕ → ℝ) (i : ℕ) : ℝ[X] := ∑ k ∈ Icc 1 i, C (v q i k) * X ^ k

omit h in
lemma pp_coeff (q : ℕ → ℕ → ℝ) (i j : ℕ) :
    (pp_i q i).coeff j = if j ∈ Icc 1 i then v q i j else 0 := by
  unfold pp_i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]

lemma Gop_pp (g : Good (xiOf μ h).q) (i : ℕ) :
    Gop (xiOf μ h).q (pp_i (xiOf μ h).q i)
      = C (-lam (xiOf μ h).q i) * pp_i (xiOf μ h).q i := by
  set q := (xiOf μ h).q with hq
  ext j
  rw [coeff_C_mul, pp_coeff]
  have e : (Gop q (pp_i q i)).coeff j = ∑ k ∈ Icc 1 i, v q i k * Qf q k j := by
    unfold pp_i
    rw [map_sum, finsetSum_coeff]
    refine sum_congr rfl fun k _ => ?_
    rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, Gop_coeff_X_pow]
    split_ifs with hk
    · rfl
    · unfold Qf
      rw [if_neg (by omega), if_neg (by omega)]
  rw [e]
  split_ifs with hj
  · rw [mem_Icc] at hj
    rw [← g.left_eigen (n := i) le_rfl hj.1 hj.2]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    simp [hk.2]
  · rw [mul_zero]
    refine sum_eq_zero fun k hk => ?_
    rw [mem_Icc] at hk hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : Qf q k 0 = 0 := by
        unfold Qf
        rw [if_pos (by omega), g.zero k hk.1]
      simp [this]
    · have : Qf q k j = 0 := by
        unfold Qf
        rw [if_neg (by omega), if_neg (by omega)]
      simp [this]

/-- Step 2 of (B): `R p_i = (-1)^i p_i`. -/
lemma pp_reflect (g : Good (xiOf μ h).q) {i : ℕ} (hi : 2 ≤ i) :
    (pp_i (xiOf μ h).q i).comp (1 - X) = C ((-1) ^ i) * pp_i (xiOf μ h).q i := by
  set q := (xiOf μ h).q with hq
  set p := pp_i q i with hp
  set d := p.comp (1 - X) - C ((-1) ^ i) * p with hd
  have hGp : Gop q p = C (-lam q i) * p := Gop_pp h g i
  have hGd : Gop q d = C (-lam q i) * d := by
    have l : ∀ (c : ℝ) (f : ℝ[X]), Gop q (C c * f) = C c * Gop q f := fun c f => by
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    have r : Gop q (p.comp (1 - X)) = (Gop q p).comp (1 - X) := Gop_reflect h p
    rw [hd, map_sub, l, r, hGp, mul_comp, C_comp]
    ring
  have hpi : p.coeff i = 1 := by
    rw [hp, pp_coeff, if_pos (by simp; omega), v_self]
  have hpdeg : p.natDegree = i := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
      (le_natDegree_of_ne_zero (by rw [hpi]; exact one_ne_zero))
    rw [hp, pp_coeff, if_neg (by simp; omega)]
  have h1X : (1 - X : ℝ[X]) = C (-1) * X + C 1 := by
    simp only [map_neg, map_one]; ring
  have hdeg1 : (1 - X : ℝ[X]).natDegree = 1 := by rw [h1X, natDegree_linear (by norm_num)]
  have hlc : (1 - X : ℝ[X]).leadingCoeff = -1 := by rw [h1X, leadingCoeff_linear (by norm_num)]
  have hRdeg : (p.comp (1 - X)).natDegree = i := by rw [natDegree_comp, hdeg1, hpdeg, mul_one]
  have hRi : (p.comp (1 - X)).coeff i = (-1) ^ i := by
    have := leadingCoeff_comp (p := p) (q := (1 - X : ℝ[X])) (by rw [hdeg1]; norm_num)
    rw [leadingCoeff, hRdeg, hlc, leadingCoeff, hpdeg, hpi, one_mul] at this
    exact this
  have hddeg : ∀ N, i ≤ N → d.coeff N = 0 := by
    intro N hN
    rw [hd, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hN with rfl | hN
    · rw [hRi, hpi]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hRdeg]; exact hN),
        coeff_eq_zero_of_natDegree_lt (by rw [hpdeg]; exact hN)]
      ring
  have hd0 : d.coeff 0 = 0 := by
    have p0 : p.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, hp, pp_coeff, if_neg (by simp)]
    have p1 : p.eval 1 = 0 := by
      rw [hp]
      unfold pp_i
      rw [eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      exact g.row_sum hi
    rw [coeff_zero_eq_eval_zero, hd, eval_sub, eval_comp, eval_mul, eval_sub, eval_one, eval_X,
      sub_zero, p1, p0, mul_zero, sub_zero]
  have : d = 0 := by
    by_contra hne
    set m := d.natDegree with hm
    have hmc : d.coeff m ≠ 0 := by
      rw [hm, coeff_natDegree]; exact leadingCoeff_ne_zero.2 hne
    have hm0 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hmc; exact absurd hd0 hmc
      · exact h0
    have hmi : m < i := not_le.1 fun hh => hmc (hddeg m hh)
    have e : (Gop q d).coeff m = d.coeff m * (-lam q m) := by
      conv_lhs => rw [d.as_sum_range_C_mul_X_pow, ← hm]
      rw [map_sum, finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add]
      · rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, Gop_coeff_X_pow, if_pos le_rfl]
        unfold Qf
        rw [if_neg (lt_irrefl _), if_pos rfl]
      · intro k hk
        rw [mem_range] at hk
        rw [← smul_eq_C_mul, map_smul, coeff_smul, Gop_coeff_X_pow, if_neg (by omega), smul_zero]
    rw [hGd, coeff_C_mul] at e
    have : d.coeff m * (lam q i - lam q m) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).elim hmc (g.ne hm0 hmi)
  exact sub_eq_zero.1 this

/-- Claim (B). -/
theorem claim_B (hne : μ ≠ 0) (hsym : μ.map (fun z => 1 - z) = μ) (i : ℕ) (hi : 5 ≤ i)
    (hodd : Odd i) : a (xiOf μ h).q i = 0 := by
  haveI := h.finite
  have g := (xiOf μ h).good (xiOf_inClass μ h hne)
  set q := (xiOf μ h).q with hq
  set M := μ.real Set.univ with hM
  have refl : ∀ f : ℝ → ℝ, Continuous f → ∫ z, f (1 - z) ∂μ = ∫ z, f z ∂μ := by
    intro f hf
    conv_rhs => rw [← hsym]
    rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hz : ∫ z, z ∂μ = M / 2 := by
    have h1 := refl (fun z => z) continuous_id
    rw [integral_sub (integrable_const 1) (h.integrable (f := fun z => z) continuous_id), integral_const,
      smul_eq_mul, mul_one] at h1
    rw [hM]; linarith
  -- Step 3: the eigenfunctional `N`
  let N : ℝ[X] → ℝ := fun f =>
    (f.derivative.eval 0 + f.derivative.eval 1) / 2 - (f.eval 1 - f.eval 0)
  have d0 : ∀ f : ℝ[X], (Gop q f).derivative.eval 0
      = ∫ z, (f.eval z - f.eval 0 - z * f.derivative.eval 0) ∂μ := by
    intro f
    -- `G f` agrees with the integral as a function, coefficient 1 included
    have c1 : ∀ f : ℝ[X], Integrable (fun z => (Gz z f).derivative.eval 0) μ ∧
        ∫ z, (Gz z f).derivative.eval 0 ∂μ = (Gop q f).derivative.eval 0 := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        simp only [Gz_add, derivative_add, eval_add, map_add]
        exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial]
        have e : ∀ p : ℝ[X], p.derivative.eval 0 = p.coeff 1 := by
          intro p
          rw [← coeff_zero_eq_eval_zero, coeff_derivative]
          simp
        have l : Gop q (C c * X ^ k) = C c * Gop q (X ^ k) := by
          rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
        simp only [e, Gz_C_mul, l, coeff_C_mul]
        exact ⟨(gen_monomial h k 1).1.const_mul c, by
          rw [integral_const_mul, (gen_monomial h k 1).2]⟩
    rw [← (c1 f).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Gz, derivative_sub, derivative_add, derivative_mul, derivative_comp, derivative_X,
      derivative_C, derivative_one, eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_C,
      eval_one, eval_zero]
    ring_nf
  have e0 : ∀ f : ℝ[X], (Gop q f).eval 0 = 0 := by
    intro f
    rw [← (gen_eval h f 0).2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Gz, eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_C, eval_one, Pi.zero_apply]
    ring_nf
  have e1 : ∀ f : ℝ[X], (Gop q f).eval 1 = 0 := by
    intro f
    rw [← (gen_eval h f 1).2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Gz, eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_C, eval_one, Pi.zero_apply]
    ring_nf
  have dR : ∀ (f : ℝ[X]) (t : ℝ), (f.comp (1 - X)).derivative.eval t
      = -f.derivative.eval (1 - t) := by
    intro f t
    simp [derivative_comp, eval_comp]
  have NG : ∀ f : ℝ[X], N (Gop q f) = -(M / 2) * N f := by
    intro f
    have d1 : (Gop q f).derivative.eval 1 = -((Gop q (f.comp (1 - X))).derivative.eval 0) := by
      have r : Gop q (f.comp (1 - X)) = (Gop q f).comp (1 - X) := Gop_reflect h f
      rw [r, dR, sub_zero, neg_neg]
    have i1 : Integrable (fun z => f.eval z) μ := h.integrable f.continuous
    have i2 : Integrable (fun z => f.eval (1 - z)) μ := h.integrable (by fun_prop)
    have i3 : Integrable (fun z : ℝ => z) μ := h.integrable continuous_id
    have A : (Gop q f).derivative.eval 0
        = (∫ z, f.eval z ∂μ) - M * f.eval 0 - M / 2 * f.derivative.eval 0 := by
      rw [d0, integral_sub (by exact i1.sub (integrable_const _)) (i3.mul_const _),
        integral_sub i1 (integrable_const _), integral_const, integral_mul_const, hz, smul_eq_mul]
    have B : (Gop q (f.comp (1 - X))).derivative.eval 0
        = (∫ z, f.eval z ∂μ) - M * f.eval 1 + M / 2 * f.derivative.eval 1 := by
      rw [d0]
      have : ∀ z : ℝ, (f.comp (1 - X)).eval z - (f.comp (1 - X)).eval 0
          - z * (f.comp (1 - X)).derivative.eval 0
          = f.eval (1 - z) - f.eval 1 + z * f.derivative.eval 1 := by
        intro z
        rw [dR]
        simp [eval_comp]
      simp_rw [this]
      rw [integral_add (by exact i2.sub (integrable_const _)) (i3.mul_const _),
        integral_sub i2 (integrable_const _), integral_const, integral_mul_const, hz, smul_eq_mul,
        refl (fun z => f.eval z) f.continuous]
    simp only [N]
    rw [d1, A, B, e0, e1]
    ring
  -- Step 4
  set p := pp_i q i with hp
  have l3 : lam q 3 = M / 2 := by
    have h3 := lam_xiOf h 2
    have r := refl (fun z => 1 - (1 - z) ^ 3 - 3 * z * (1 - z) ^ 2) (by fun_prop)
    have s : (∫ z, (1 - (1 - (1 - z)) ^ 3 - 3 * (1 - z) * (1 - (1 - z)) ^ 2) ∂μ)
        + ∫ z, (1 - (1 - z) ^ 3 - 3 * z * (1 - z) ^ 2) ∂μ = M := by
      rw [← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
      have : ∀ z : ℝ, (1 - (1 - (1 - z)) ^ 3 - 3 * (1 - z) * (1 - (1 - z)) ^ 2)
          + (1 - (1 - z) ^ 3 - 3 * z * (1 - z) ^ 2) = 1 := fun z => by ring
      simp_rw [this]
      rw [integral_const, smul_eq_mul, mul_one]
    rw [r] at s
    norm_num at h3
    rw [← hq] at h3
    linarith
  have hGp : Gop q p = C (-lam q i) * p := Gop_pp h g i
  have Np : N p = 0 := by
    have h1 := NG p
    have h2 : N (Gop q p) = -lam q i * N p := by
      simp only [N, hGp, derivative_C_mul, eval_mul, eval_C]
      ring
    rw [h2] at h1
    have h3 : lam q 3 < lam q i := g.mono (by norm_num) (by omega)
    have : (lam q i - M / 2) * N p = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_left (by rw [← l3]; exact sub_ne_zero.2 h3.ne')
  have p0 : p.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, hp, pp_coeff, if_neg (by simp)]
  have p1 : p.eval 1 = 0 := by
    rw [hp]
    unfold pp_i
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact g.row_sum (by omega)
  have p' : p.derivative.eval 0 = a q i := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hp, pp_coeff, if_pos (by simp; omega)]
    simp [a]
  have p'1 : p.derivative.eval 1 = p.derivative.eval 0 := by
    have r : p.comp (1 - X) = C ((-1) ^ i) * p := pp_reflect h g (by omega)
    rw [hodd.neg_one_pow] at r
    have := congrArg (fun f => f.derivative.eval 0) r
    simp only [dR, sub_zero, derivative_C_mul, eval_mul, eval_C] at this
    linarith
  simp only [N, p0, p1, p'1, p'] at Np
  linarith

end XiZeros
