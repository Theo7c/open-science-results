import Mathlib
import XYGIN.Site
import XYGIN.Pairs
import XYGIN.Gibbs

/-! The final theorem. -/

namespace XYGIN

open Matrix Kronecker
open scoped ComplexOrder

theorem letters_pos {Λ : Type} (n : Λ → ℕ) (i j : Fin 3) (h : i ≠ j) (x : Λ)
    (w : List (Matrix (Fin (n x + 1) × Fin (n x + 1)) (Fin (n x + 1) × Fin (n x + 1)) ℂ))
    (hw : ∀ g ∈ w, g ∈ LG n i j x) : 0 ≤ w.prod.trace := by
  have : ∃ v : List (Fin 3 × ℂ × ℂ), (∀ l ∈ v, l ∈ good i j) ∧ v.map (lett (n x)) = w := by
    induction w with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons g w ih =>
      obtain ⟨v, hv, hv'⟩ := ih fun g hg => hw g (by simp [hg])
      obtain ⟨l, hl, e⟩ := hw g (by simp)
      refine ⟨l :: v, ?_, by rw [List.map_cons, hv', e]⟩
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      exacts [hl, hv k hk]
  obtain ⟨v, hv, rfl⟩ := this
  exact trace_word (n x) i j h v hv

theorem inequality8 : Inequality8 := by
  intro n hn w
  have hc : (0 : ℂ) ≤ ((n : ℂ) / 2)⁻¹ := by positivity
  have key : ∃ c : ℂ, 0 ≤ c ∧ ∃ v : List (Fin 3 × ℂ × ℂ), (∀ l ∈ v, l ∈ good 2 0) ∧
      (w.map (Letter.op n)).prod = c • (v.map (lett n)).prod := by
    induction w with
    | nil => exact ⟨1, zero_le_one, [], by simp, by simp⟩
    | cons a w ih =>
      obtain ⟨c, h0, v, hv, e⟩ := ih
      have : ∃ l ∈ good 2 0, Letter.op n a = ((n : ℂ) / 2)⁻¹ • lett n l := by
        cases a
        · exact ⟨(2, 1, 1), by simp [good], by simp [Letter.op, lett, Matrix.smul_kronecker, Matrix.kronecker_smul]⟩
        · exact ⟨(2, 1, -1), by simp [good],
            by simp [Letter.op, lett, Matrix.smul_kronecker, Matrix.kronecker_smul, sub_eq_add_neg]⟩
        · exact ⟨(0, 1, 1), by simp [good],
            by simp [Letter.op, lett, Matrix.smul_kronecker, Matrix.kronecker_smul, add_comm]⟩
        · exact ⟨(0, -1, 1), by simp [good],
            by simp [Letter.op, lett, Matrix.smul_kronecker, Matrix.kronecker_smul, sub_eq_add_neg, add_comm]⟩
      obtain ⟨l, hl, hl'⟩ := this
      refine ⟨((n : ℂ) / 2)⁻¹ * c, mul_nonneg hc h0, l :: v, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        exacts [hl, hv k hk]
      · rw [List.map_cons, List.prod_cons, e, hl', smul_mul_smul_comm, List.map_cons, List.prod_cons]
  obtain ⟨c, h0, v, hv, e⟩ := key
  rw [e, Matrix.trace_smul, smul_eq_mul]
  exact mul_nonneg h0 (trace_word n 2 0 (by decide) v hv)

theorem half_nonneg {x : ℂ} (h : 0 ≤ 2 * x) : 0 ≤ x := by
  have := mul_nonneg (show (0 : ℂ) ≤ 1 / 2 by positivity) h
  rwa [← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at this

section

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ)

theorem one_point (i j : Fin 3) (h : i ≠ j) (F : Finset (Λ → ℕ)) (Ji Jj : (Λ → ℕ) → ℝ) (h1 : ∀ m, 0 ≤ Ji m)
    (h2 : ∀ m, 0 ≤ Jj m) (β : ℝ) (hβ : 0 < β) (k : Λ → ℕ) : 0 ≤ gibbs n (ham n i j F Ji Jj) β (prodOp n i k) := by
  obtain ⟨z, hz, ez⟩ := Z_pos n (ham_herm n i j F Ji Jj) β
  have hE := dbl_expH_mem n i j F Ji Jj Ji Jj h1 h2 (fun _ => le_rfl) (fun _ => le_rfl) β hβ.le
  have := trace_ccone (letters_pos n i j h) (mul_mem (cone_le (Pr_i n i j k).1) hE)
  rw [dL_apply, dR_apply, add_mul, dbl_mul, dbl_mul, one_mul, Matrix.trace_add, trace_dbl, trace_dbl, ez] at this
  have h0 : 0 ≤ (prodOp n i k * expH n (ham n i j F Ji Jj) β).trace * (z : ℂ) := by
    apply half_nonneg; convert this using 1; ring
  have hz' : (0 : ℂ) ≤ ((z⁻¹ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have := mul_nonneg h0 hz'
  rw [gibbs, ez]
  convert this using 1
  have : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  push_cast; field_simp

/-- The doubling argument for two observables; `e = 1` for equal directions and `e = -1` for different ones. -/
theorem two_point (i j : Fin 3) (h : i ≠ j) (F : Finset (Λ → ℕ)) (Ji Jj : (Λ → ℕ) → ℝ) (h1 : ∀ m, 0 ≤ Ji m)
    (h2 : ∀ m, 0 ≤ Jj m) (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (e : ℂ) (a b : Op n)
    (ha : Pr (LG n i j) 1 a) (hb : Pr (LG n i j) e b) :
    let H := ham n i j F Ji Jj
    0 ≤ e * (schwinger n H β s a b - gibbs n H β a * gibbs n H β b) := by
  intro H
  obtain ⟨z, hz, ez⟩ := Z_pos n (ham_herm n i j F Ji Jj) β
  have hE1 := dbl_expH_mem n i j F Ji Jj Ji Jj h1 h2 (fun _ => le_rfl) (fun _ => le_rfl) (s * β)
    (mul_nonneg hs.1 hβ.le)
  have hE2 := dbl_expH_mem n i j F Ji Jj Ji Jj h1 h2 (fun _ => le_rfl) (fun _ => le_rfl) ((1 - s) * β)
    (mul_nonneg (sub_nonneg.2 hs.2) hβ.le)
  have := trace_ccone (letters_pos n i j h)
    (mul_mem (mul_mem (mul_mem (cone_le ha.2) hE1) (cone_le hb.2)) hE2)
  change 0 ≤ (_ * dbl (expH n H (s * β)) (expH n H (s * β)) * _ *
    dbl (expH n H ((1 - s) * β)) (expH n H ((1 - s) * β))).trace at this
  have e12 : expH n H (s * β) * expH n H ((1 - s) * β) = expH n H β := by rw [expH_mul]; congr 1; ring
  have e21 : expH n H ((1 - s) * β) * expH n H (s * β) = expH n H β := by rw [expH_mul]; congr 1; ring
  change (expH n H β).trace = _ at ez
  have ta : (a * expH n H (s * β) * expH n H ((1 - s) * β)).trace = (a * expH n H β).trace := by
    rw [Matrix.mul_assoc, e12]
  have tb : (expH n H (s * β) * b * expH n H ((1 - s) * β)).trace = (b * expH n H β).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e21, Matrix.trace_mul_comm]
  rw [one_smul, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, dL_apply, dR_apply, dL_apply, dR_apply] at this
  rw [schwinger, gibbs, gibbs, ez]
  clear hE1 hE2 e21
  generalize expH n H (s * β) = E1 at *
  generalize expH n H ((1 - s) * β) = E2 at *
  simp only [sub_mul, mul_sub, dbl_mul, one_mul, mul_one, Matrix.trace_sub, trace_dbl, ta, tb, e12, ez, smul_eq_mul] at this
  have h0 : 0 ≤ e * ((a * E1 * b * E2).trace * z
      - (a * expH n H β).trace * (b * expH n H β).trace) := by
    apply half_nonneg; convert this using 1; ring
  have hz' : (0 : ℂ) ≤ ((z⁻¹ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have := mul_nonneg h0 hz'
  convert this using 1
  have : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  push_cast; field_simp

end

theorem correlations : Correlations := by
  intro Λ _ _ n i j h F Ji Jj h1 h2 β hβ H
  refine ⟨fun k => one_point n i j h F Ji Jj h1 h2 β hβ k, fun k l s hs => ⟨?_, ?_⟩⟩
  · have := two_point n i j h F Ji Jj h1 h2 β hβ s hs 1 _ _ (Pr_i n i j k) (Pr_i n i j l)
    simpa only [one_mul] using this
  · have := two_point n i j h F Ji Jj h1 h2 β hβ s hs (-1) _ _ (Pr_i n i j k) (Pr_j n i j l)
    simp only [neg_one_mul] at this
    exact neg_nonneg.1 this

theorem monotonicity : Monotonicity := by
  intro Λ _ _ n i j h F Ji Jj Ji' Jj' h1 h2 h3 h4 β hβ k
  obtain ⟨z, hz, ez⟩ := Z_pos n (ham_herm n i j F Ji Jj) β
  obtain ⟨z', hz', ez'⟩ := Z_pos n (ham_herm n i j F Ji' Jj') β
  have hE := dbl_expH_mem n i j F Ji Jj Ji' Jj' h1 h2 h3 h4 β hβ.le
  have := trace_ccone (letters_pos n i j h) (mul_mem (cone_le (Pr_i n i j k).2) hE)
  rw [one_smul, dL_apply, dR_apply, sub_mul, dbl_mul, dbl_mul, one_mul, one_mul, Matrix.trace_sub, trace_dbl, trace_dbl,
    ez, ez'] at this
  have h0 : (0 : ℂ) ≤ ((z⁻¹ * z'⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have := mul_nonneg this h0
  rw [← sub_nonneg, gibbs, gibbs, ez, ez']
  convert this using 1
  have q : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have q' : (z' : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  push_cast; field_simp

/-- **Main theorem.** -/
theorem xygin_full : FullStatement := ⟨spinRelations, inequality8, correlations, monotonicity⟩

end XYGIN

#print axioms XYGIN.xygin_full
