import Mathlib
import XYGIN.SpinRel

/-! The partition function is positive. -/

namespace XYGIN

open Matrix
open scoped ComplexOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ)

theorem prodOp_herm (i : Fin 3) (m : Λ → ℕ) : (prodOp n i m).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  simp only [prodOp, star_prod]
  exact Finset.prod_congr rfl fun x _ => ((spin_herm (n x) i).pow (m x)).apply _ _

theorem ham_herm (i j : Fin 3) (F : Finset (Λ → ℕ)) (Ji Jj : (Λ → ℕ) → ℝ) : (ham n i j F Ji Jj).IsHermitian := by
  rw [Matrix.IsHermitian, ham, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, prodOp_herm, prodOp_herm]
  simp

theorem expH_mul (H : Op n) (s t : ℝ) : expH n H s * expH n H t = expH n H (s + t) := by
  rw [expH, expH, expH, ← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _), ← add_smul]
  congr 2; push_cast; ring

theorem expH_herm {H : Op n} (hH : H.IsHermitian) (t : ℝ) : (expH n H t)ᴴ = expH n H t := by
  rw [expH, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH]; simp

/-- `Tr e^{-tH}` is a positive real number. -/
theorem Z_pos {H : Op n} (hH : H.IsHermitian) (t : ℝ) : ∃ z : ℝ, 0 < z ∧ (expH n H t).trace = (z : ℂ) := by
  have e : expH n H t = (expH n H (t / 2))ᴴ * expH n H (t / 2) := by
    rw [expH_herm n hH, expH_mul, add_halves]
  have h0 : 0 ≤ (expH n H t).trace := by
    rw [e]; exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have h1 : (expH n H t).trace ≠ 0 := by
    rw [e, Ne, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
    exact (Matrix.isUnit_exp _).ne_zero
  have h2 := Complex.nonneg_iff.1 h0
  have h3 : (expH n H t).trace = (((expH n H t).trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h2.2])
  refine ⟨_, lt_of_le_of_ne h2.1 fun h => h1 ?_, h3⟩
  rw [h3, ← h]; simp

end XYGIN
