/- Claim (C): `a₅`, `a₆` in closed form, the two-atom measure, and failure for every `n ≥ 6`. -/
import XiZeros.PartB

open MeasureTheory
open Set (Ioo)
open scoped ENNReal NNReal

namespace XiZeros
open Finset

/-! ### Section 4: `a₅` and `a₆` for every `Λ = x² μ` -/

section Formulas
variable {μ : Measure ℝ} (h : Good01 μ) (hne : μ ≠ 0)
include h

/-- The rates up to `b = 8`, written with `h_m = ∫ (1-x)^m Λ(dx) = mom μ 2 m`. -/
lemma xiOf_q_h (b j : ℕ) (hj : j < b) (hj1 : 1 ≤ j) :
    (xiOf μ h).q b j = (b.choose (b - j + 1) : ℝ) *
      ∑ i ∈ range (b - j - 1 + 1), (-1 : ℝ) ^ i * ((b - j - 1).choose i) * mom μ 2 (j - 1 + i) := by
  rw [xiOf_q μ h b j hj hj1, ← mom_expand h, show b - j - 1 + 2 = b - j + 1 by omega]

include hne

lemma xiOf_lams (m : ℕ) :
    lam (xiOf μ h).q (m + 2) = lam (xiOf μ h).q (m + 1) + (m + 1 : ℕ) * mom μ 2 m := by
  rw [← xiOf_pp μ h]
  exact (xiOf μ h).lam_succ m

theorem a_five_formula : a (xiOf μ h).q 5
    = (2 * mom μ 2 3 - mom μ 2 2) / (2 * (3 * mom μ 2 2 + 4 * mom μ 2 3)) := by
  have hc := xiOf_inClass μ h hne
  have g := (xiOf μ h).good hc
  have p1 := mom_pos h hne 2 1
  have p2 := mom_pos h hne 2 2
  have p3 := mom_pos h hne 2 3
  have s1 := xiOf_lams h hne 1
  have s2 := xiOf_lams h hne 2
  have s3 := xiOf_lams h hne 3
  norm_num at s1 s2 s3
  have e4 := v_sub_one (xiOf μ h) hc 3
  norm_num at e4
  have e3 := g.eqn (i := 5) (j := 3) (by norm_num) (by norm_num)
  have e2 := g.eqn (i := 5) (j := 2) (by norm_num) (by norm_num)
  have rs := g.row_sum (i := 5) (by norm_num)
  rw [show Ioc 3 5 = {4, 5} by decide, sum_pair (by decide), v_self, e4] at e3
  rw [show Ioc 2 5 = {3, 4, 5} by decide, sum_insert (by decide), sum_pair (by decide), v_self, e4]
    at e2
  rw [show Icc 1 5 = {1, 2, 3, 4, 5} by decide, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_pair (by decide), v_self, e4] at rs
  rw [xiOf_q_h h 4 3 (by norm_num) (by norm_num), xiOf_q_h h 5 3 (by norm_num) (by norm_num)] at e3
  rw [xiOf_q_h h 3 2 (by norm_num) (by norm_num), xiOf_q_h h 4 2 (by norm_num) (by norm_num),
    xiOf_q_h h 5 2 (by norm_num) (by norm_num)] at e2
  norm_num [sum_range_succ, Nat.choose] at e3 e2
  unfold a
  set q := (xiOf μ h).q
  have d53 : lam q 5 - lam q 3 = 3 * mom μ 2 2 + 4 * mom μ 2 3 := by rw [s3, s2]; ring
  have d52 : lam q 5 - lam q 2 = 2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3 := by
    rw [s3, s2, s1]; ring
  have n53 : (3 * mom μ 2 2 + 4 * mom μ 2 3) ≠ 0 := by positivity
  have n52 : (2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3) ≠ 0 := by positivity
  rw [d53] at e3
  rw [d52] at e2
  have v3 : v q 5 3 = (5 * mom μ 2 2 + 10 * mom μ 2 3) / (3 * mom μ 2 2 + 4 * mom μ 2 3) := by
    rw [eq_div_iff n53]
    linear_combination e3
  have v2 : v q 5 2 = -(v q 5 3 * (3 * mom μ 2 1) - (5 / 2) * (4 * (mom μ 2 1 - mom μ 2 2))
        + 5 * (mom μ 2 1 - 2 * mom μ 2 2 + mom μ 2 3))
        / (2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3) := by
    rw [eq_div_iff n52]
    linear_combination e2
  have v1 : v q 5 1 = -(1 - 5 / 2 + v q 5 3 + v q 5 2) := by linear_combination rs
  rw [v1, v2, v3]
  field_simp
  ring

theorem a_six_formula : a (xiOf μ h).q 6
    = (2 * mom μ 2 2 * mom μ 2 3 + 4 * mom μ 2 3 ^ 2 - 5 * mom μ 2 2 * mom μ 2 4
        + mom μ 2 3 * mom μ 2 4 - 5 * mom μ 2 4 ^ 2)
      / ((4 * mom μ 2 3 + 5 * mom μ 2 4)
        * (2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4)) := by
  have hc := xiOf_inClass μ h hne
  have g := (xiOf μ h).good hc
  have p1 := mom_pos h hne 2 1
  have p2 := mom_pos h hne 2 2
  have p3 := mom_pos h hne 2 3
  have p4 := mom_pos h hne 2 4
  have s1 := xiOf_lams h hne 1
  have s2 := xiOf_lams h hne 2
  have s3 := xiOf_lams h hne 3
  have s4 := xiOf_lams h hne 4
  norm_num at s1 s2 s3 s4
  have e5 := v_sub_one (xiOf μ h) hc 4
  norm_num at e5
  have e4 := g.eqn (i := 6) (j := 4) (by norm_num) (by norm_num)
  have e3 := g.eqn (i := 6) (j := 3) (by norm_num) (by norm_num)
  have e2 := g.eqn (i := 6) (j := 2) (by norm_num) (by norm_num)
  have rs := g.row_sum (i := 6) (by norm_num)
  rw [show Ioc 4 6 = {5, 6} by decide, sum_pair (by decide), v_self, e5] at e4
  rw [show Ioc 3 6 = {4, 5, 6} by decide, sum_insert (by decide), sum_pair (by decide), v_self, e5]
    at e3
  rw [show Ioc 2 6 = {3, 4, 5, 6} by decide, sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), v_self, e5] at e2
  rw [show Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
    v_self, e5] at rs
  rw [xiOf_q_h h 5 4 (by norm_num) (by norm_num), xiOf_q_h h 6 4 (by norm_num) (by norm_num)] at e4
  rw [xiOf_q_h h 4 3 (by norm_num) (by norm_num), xiOf_q_h h 5 3 (by norm_num) (by norm_num),
    xiOf_q_h h 6 3 (by norm_num) (by norm_num)] at e3
  rw [xiOf_q_h h 3 2 (by norm_num) (by norm_num), xiOf_q_h h 4 2 (by norm_num) (by norm_num),
    xiOf_q_h h 5 2 (by norm_num) (by norm_num), xiOf_q_h h 6 2 (by norm_num) (by norm_num)] at e2
  norm_num [sum_range_succ, Nat.choose] at e4 e3 e2
  unfold a
  set q := (xiOf μ h).q
  have d64 : lam q 6 - lam q 4 = 4 * mom μ 2 3 + 5 * mom μ 2 4 := by rw [s4, s3]; ring
  have d63 : lam q 6 - lam q 3 = 3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4 := by
    rw [s4, s3, s2]; ring
  have d62 : lam q 6 - lam q 2
      = 2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4 := by
    rw [s4, s3, s2, s1]; ring
  have n64 : (4 * mom μ 2 3 + 5 * mom μ 2 4) ≠ 0 := by positivity
  have n63 : (3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4) ≠ 0 := by positivity
  have n62 : (2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4) ≠ 0 := by positivity
  rw [d64] at e4
  rw [d63] at e3
  rw [d62] at e2
  have v4 : v q 6 4 = (10 * mom μ 2 3 + 20 * mom μ 2 4) / (4 * mom μ 2 3 + 5 * mom μ 2 4) := by
    rw [eq_div_iff n64]
    linear_combination e4
  have v3 : v q 6 3 = -(v q 6 4 * (6 * mom μ 2 2) - 3 * (10 * (mom μ 2 2 - mom μ 2 3))
        + 15 * (mom μ 2 2 - 2 * mom μ 2 3 + mom μ 2 4))
        / (3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4) := by
    rw [eq_div_iff n63]
    linear_combination e3
  have v2 : v q 6 2 = -(v q 6 3 * (3 * mom μ 2 1) + v q 6 4 * (4 * (mom μ 2 1 - mom μ 2 2))
        - 3 * (5 * (mom μ 2 1 - 2 * mom μ 2 2 + mom μ 2 3))
        + 6 * (mom μ 2 1 - 3 * mom μ 2 2 + 3 * mom μ 2 3 - mom μ 2 4))
        / (2 * mom μ 2 1 + 3 * mom μ 2 2 + 4 * mom μ 2 3 + 5 * mom μ 2 4) := by
    rw [eq_div_iff n62]
    linear_combination e2
  have v1 : v q 6 1 = -(1 - 3 + v q 6 4 + v q 6 3 + v q 6 2) := by linear_combination rs
  rw [v1, v2, v3, v4]
  field_simp
  ring

end Formulas

/-! ### Atomic symmetric measures -/

/-- `w (δ_{1/2-√t} + δ_{1/2+√t}) + w₀ δ_{1/2}` -/
noncomputable def atoms (w t w0 : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • (Measure.dirac (1 / 2 - √t) + Measure.dirac (1 / 2 + √t))
    + ENNReal.ofReal w0 • Measure.dirac (1 / 2)

lemma sqrt_lt_half {t : ℝ} (ht : t < 1 / 4) : √t < 1 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; linarith

lemma atoms_finite (w t w0 : ℝ) : IsFiniteMeasure (atoms w t w0) := by
  unfold atoms
  haveI := Measure.smul_finite (Measure.dirac (1 / 2 - √t) + Measure.dirac (1 / 2 + √t))
    (ENNReal.ofReal_ne_top (r := w))
  haveI := Measure.smul_finite (Measure.dirac (1 / 2 : ℝ)) (ENNReal.ofReal_ne_top (r := w0))
  infer_instance

lemma atoms_good (w t w0 : ℝ) (ht : t < 1 / 4) : Good01 (atoms w t w0) where
  finite := atoms_finite w t w0
  supp := by
    have h1 := sqrt_lt_half ht
    have h0 := Real.sqrt_nonneg t
    have m : ∀ z : ℝ, z ∈ Ioo (0 : ℝ) 1 → ∀ᵐ x ∂Measure.dirac z, x ∈ Ioo (0 : ℝ) 1 :=
      fun z hz => (ae_dirac_iff measurableSet_Ioo).2 hz
    unfold atoms
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
      · exact m _ ⟨by linarith, by linarith⟩
      · exact m _ ⟨by linarith, by linarith⟩
    · exact Measure.ae_smul_measure (m _ ⟨by norm_num, by norm_num⟩) _

lemma atoms_ne (w t w0 : ℝ) (hw : 0 < w) : atoms w t w0 ≠ 0 := by
  intro e
  have := congrArg (fun m : Measure ℝ => m Set.univ) e
  simp [atoms, not_le.2 hw] at this

lemma atoms_symm (w t w0 : ℝ) : (atoms w t w0).map (fun z => 1 - z) = atoms w t w0 := by
  have hm : Measurable fun z : ℝ => 1 - z := measurable_const.sub measurable_id
  unfold atoms
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  rw [show (1 : ℝ) - (1 / 2 - √t) = 1 / 2 + √t by ring,
    show (1 : ℝ) - (1 / 2 + √t) = 1 / 2 - √t by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    add_comm (Measure.dirac (1 / 2 + √t))]
  all_goals exact hm.aemeasurable

lemma atoms_integral (w t w0 : ℝ) (hw : 0 ≤ w) (hw0 : 0 ≤ w0) (f : ℝ → ℝ) :
    ∫ z, f z ∂(atoms w t w0)
      = w * (f (1 / 2 - √t) + f (1 / 2 + √t)) + w0 * f (1 / 2) := by
  have d : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  unfold atoms
  rw [integral_add_measure (((d _).add_measure (d _)).smul_measure ENNReal.ofReal_ne_top)
    ((d _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_add_measure (d _) (d _), integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal hw0, smul_eq_mul, smul_eq_mul]

/-- `h₁, …, h₆` for the atomic measures. -/
lemma atoms_h (w t w0 : ℝ) (hw : 0 ≤ w) (hw0 : 0 ≤ w0) (ht : 0 ≤ t) :
    mom (atoms w t w0) 2 1 = w * (1 / 4 - t) + w0 / 8 ∧
    mom (atoms w t w0) 2 2 = w * (2 * (1 / 4 - t) ^ 2) + w0 / 16 ∧
    mom (atoms w t w0) 2 3 = w * (1 / 4 - t) ^ 2 + w0 / 32 ∧
    mom (atoms w t w0) 2 4 = w * ((1 / 4 - t) ^ 2 * (1 / 2 + 2 * t)) + w0 / 64 ∧
    mom (atoms w t w0) 2 5 = w * ((1 / 4 - t) ^ 2 * (1 / 4 + 3 * t)) + w0 / 128 ∧
    mom (atoms w t w0) 2 6 = w * ((1 / 4 - t) ^ 2 * (1 / 8 + 3 * t + 2 * t ^ 2)) + w0 / 256 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, √t = s ∧ t = s ^ 2 :=
    ⟨√t, rfl, (Real.sq_sqrt ht).symm⟩
  unfold mom
  simp only [atoms_integral w (s ^ 2) w0 hw hw0, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Section 5 -/

/-- `s² = (√241 - 14)/20` -/
noncomputable def V : ℝ := (√241 - 14) / 20

lemma r_sq : (√241 : ℝ) ^ 2 = 241 := Real.sq_sqrt (by norm_num)

lemma r_bounds : (15.524 : ℝ) < √241 ∧ √241 < 15.525 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma V_bounds : (0.076 : ℝ) < V ∧ V < 0.077 := by
  have := r_bounds
  unfold V
  constructor <;> linarith [this.1, this.2]

lemma V_lt : V < 1 / 4 := by linarith [V_bounds.2]

/-- `Λ* = x² (δ_{1/2-s} + δ_{1/2+s})` -/
noncomputable def muStar : Measure ℝ := atoms 1 V 0

lemma muStar_good : Good01 muStar := atoms_good _ _ _ V_lt
lemma muStar_ne : muStar ≠ 0 := atoms_ne _ _ _ one_pos

noncomputable def XiStar : Xi := xiOf muStar muStar_good

lemma XiStar_inClass : XiStar.InClass := xiOf_inClass _ _ muStar_ne

/-- For symmetric measures with `h₄/h₂ = (√241 - 9)/20`, `a₆ = 0`. -/
lemma a_six_zero {μ : Measure ℝ} (h : Good01 μ) (hne : μ ≠ 0)
    (h3 : mom μ 2 3 = mom μ 2 2 / 2) (h4 : mom μ 2 4 = (√241 - 9) / 20 * mom μ 2 2) :
    a (xiOf μ h).q 6 = 0 := by
  rw [a_six_formula h hne, div_eq_zero_iff]
  left
  rw [h3, h4]
  linear_combination (-(mom μ 2 2) ^ 2 / 80) * r_sq

lemma a_six_star : a XiStar.q 6 = 0 := by
  have V0 : (0 : ℝ) ≤ V := by linarith [V_bounds.1]
  obtain ⟨_, h2, h3, h4, _⟩ := atoms_h 1 V 0 (by norm_num) le_rfl V0
  refine a_six_zero muStar_good muStar_ne ?_ ?_
  · unfold muStar; rw [h3, h2]; ring
  · unfold muStar; rw [h4, h2]; unfold V; ring

lemma a_odd_star (i : ℕ) (hi : 5 ≤ i) (ho : Odd i) : a XiStar.q i = 0 :=
  claim_B muStar_good muStar_ne (atoms_symm _ _ _) i hi ho

/-- Claim (C): at least `⌊(n-1)/2⌋` zeros for every `n ≥ 6`. -/
theorem claim_C (n : ℕ) (hn : 6 ≤ n) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : IsFactor XiStar.q n U) : (n - 1) / 2 ≤ zeroCount U := by
  classical
  rw [(XiStar.good XiStar_inClass).zeroCount_eq hU]
  have sub : insert 6 ((range ((n - 3) / 2)).image fun k => 2 * k + 5)
      ⊆ (Icc 1 n).filter (fun i => a XiStar.q i = 0) := by
    intro i hi
    rw [mem_insert, mem_image] at hi
    rw [mem_filter, mem_Icc]
    rcases hi with rfl | ⟨k, hk, rfl⟩
    · exact ⟨⟨by omega, hn⟩, a_six_star⟩
    · rw [mem_range] at hk
      exact ⟨⟨by omega, by omega⟩, a_odd_star _ (by omega) ⟨k + 2, by ring⟩⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_insert_of_notMem, card_image_of_injective, card_range]
  · omega
  · intro x y hxy; simp only at hxy; omega
  · rw [mem_image]
    rintro ⟨k, _, hk⟩
    omega

/-- **The conjecture fails for every `n ≥ 6`**: `Ξ*` is in 𝒳, its factorisation exists, and every
factorisation has more than `⌊(n-1)/2⌋ - 1` zeros in the first column of `U⁻¹`. -/
theorem conjecture_fails (n : ℕ) (hn : 6 ≤ n) :
    XiStar.InClass ∧ (∃ U, IsFactor XiStar.q n U) ∧
      ∀ U, IsFactor XiStar.q n U → (n - 1) / 2 - 1 < zeroCount U := by
  refine ⟨XiStar_inClass, (XiStar.good XiStar_inClass).exists_factor n, fun U hU => ?_⟩
  have := claim_C n hn U hU
  omega

/-- `ψ₆ = 2` and `ψ₇ = 3` for `Ξ*`. -/
theorem psi_six_seven (n : ℕ) (hn : n = 6 ∨ n = 7) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : IsFactor XiStar.q n U) : zeroCount U = n - 4 := by
  have h1 := claim_C n (by omega) U hU
  have h2 := claim_A XiStar XiStar_inClass n U hU
  omega

end XiZeros
