import Mathlib
import XYGIN.Defs

/-! The spin matrices satisfy the usual relations. -/

namespace XYGIN

open Matrix
open scoped ComplexOrder

theorem ladder_sq (n a : ℕ) (h : a ≤ n) : ladder n a * ladder n a = ((a : ℂ) + 1) * ((n : ℂ) - a) := by
  have : (0 : ℝ) ≤ ((a : ℝ) + 1) * ((n : ℝ) - a) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast h))
  rw [ladder, ← Complex.ofReal_mul, Real.mul_self_sqrt this]; push_cast; ring

/-- Raising matrix. -/
noncomputable def up (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun a b => if (a : ℕ) + 1 = b then ladder n a else 0

/-- Lowering matrix. -/
noncomputable def dn (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun a b => if (b : ℕ) + 1 = a then ladder n b else 0

theorem spin0 (n : ℕ) : spin n 0 = (1 / 2 : ℂ) • (up n + dn n) := by
  ext a b
  simp only [spin, up, dn, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  split_ifs <;> first | omega | ring

theorem spin1 (n : ℕ) : spin n 1 = (-Complex.I / 2 : ℂ) • (up n - dn n) := by
  ext a b
  simp only [spin, up, dn, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  split_ifs <;> first | omega | ring

theorem spin2 (n : ℕ) : spin n 2 = Matrix.diagonal fun a : Fin (n + 1) => (n : ℂ) / 2 - (a : ℕ) := rfl

theorem up_dn (n : ℕ) : up n * dn n = Matrix.diagonal fun a : Fin (n + 1) => ((a : ℕ) + 1 : ℂ) * (n - (a : ℕ)) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [up, dn, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases ha : (a : ℕ) + 1 < n + 1
  · rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, ha⟩]
    · by_cases hab : a = b
      · subst hab; simp [ladder_sq n a (by omega)]
      · have : (b : ℕ) ≠ a := fun h => hab (Fin.ext h.symm)
        simp [hab, this]
    · intro c _ hc
      have : (a : ℕ) + 1 ≠ c := fun h => hc (Fin.ext h.symm)
      simp [this]
    · simp
  · have h1 : (a : ℕ) = n := by omega
    rw [Finset.sum_eq_zero]
    · simp [h1]
    · intro c _
      have : (a : ℕ) + 1 ≠ c := by omega
      simp [this]

theorem dn_up (n : ℕ) : dn n * up n = Matrix.diagonal fun a : Fin (n + 1) => ((a : ℕ) : ℂ) * (n - (a : ℕ) + 1) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [up, dn, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases ha : 0 < (a : ℕ)
  · rw [Finset.sum_eq_single ⟨(a : ℕ) - 1, by omega⟩]
    · have e : (a : ℕ) - 1 + 1 = a := by omega
      by_cases hab : a = b
      · subst hab
        simp only [e, ite_true, ladder_sq n ((a : ℕ) - 1) (by omega)]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      · have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
        simp [hab, this, e]
    · intro c _ hc
      have : (c : ℕ) + 1 ≠ a := fun h => hc (Fin.ext (by simp only; omega))
      simp [this]
    · simp
  · have h1 : (a : ℕ) = 0 := by omega
    rw [Finset.sum_eq_zero]
    · simp [h1]
    · intro c _
      have : (c : ℕ) + 1 ≠ a := by omega
      simp [this]

theorem diag_up (n : ℕ) : spin n 2 * up n - up n * spin n 2 = up n := by
  ext a b
  rw [spin2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [up]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · ring

theorem diag_dn (n : ℕ) : spin n 2 * dn n - dn n * spin n 2 = -dn n := by
  ext a b
  rw [spin2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  simp only [dn]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · ring

theorem up_dn_comm (n : ℕ) : up n * dn n - dn n * up n = (2 : ℂ) • spin n 2 := by
  rw [up_dn, dn_up, spin2, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1; funext a; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem up_conj (n : ℕ) : (up n)ᴴ = dn n := by
  ext a b
  simp only [Matrix.conjTranspose_apply, up, dn]
  split_ifs <;> simp [ladder]

theorem dn_conj (n : ℕ) : (dn n)ᴴ = up n := by rw [← up_conj, Matrix.conjTranspose_conjTranspose]

theorem spin_herm (n : ℕ) (i : Fin 3) : (spin n i).IsHermitian := by
  fin_cases i
  · change (spin n 0)ᴴ = spin n 0
    rw [spin0, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, up_conj, dn_conj, add_comm (dn n)]; simp
  · change (spin n 1)ᴴ = spin n 1
    rw [spin1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, up_conj, dn_conj, ← neg_sub, smul_neg, ← neg_smul]
    congr 1; simp [neg_div]
  · change (spin n 2)ᴴ = spin n 2
    rw [spin2, Matrix.diagonal_conjTranspose]; congr 1; funext a; simp

theorem spin_comm (n : ℕ) (i : Fin 3) :
    spin n i * spin n (i + 1) - spin n (i + 1) * spin n i = Complex.I • spin n (i + 2) := by
  have h1 := diag_up n
  have h2 := diag_dn n
  have h3 := up_dn_comm n
  fin_cases i
  · change spin n 0 * spin n 1 - spin n 1 * spin n 0 = Complex.I • spin n 2
    have : spin n 0 * spin n 1 - spin n 1 * spin n 0 = (Complex.I / 2) • (up n * dn n - dn n * up n) := by
      rw [spin0, spin1]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [this, h3, smul_smul]; congr 1; ring
  · change spin n 1 * spin n 2 - spin n 2 * spin n 1 = Complex.I • spin n 0
    have : spin n 1 * spin n 2 - spin n 2 * spin n 1 = (Complex.I / 2) • ((spin n 2 * up n - up n * spin n 2)
        - (spin n 2 * dn n - dn n * spin n 2)) := by
      rw [spin1]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      module
    rw [this, h1, h2, spin0]; module
  · change spin n 2 * spin n 0 - spin n 0 * spin n 2 = Complex.I • spin n 1
    have : spin n 2 * spin n 0 - spin n 0 * spin n 2 = (1 / 2 : ℂ) • ((spin n 2 * up n - up n * spin n 2)
        + (spin n 2 * dn n - dn n * spin n 2)) := by
      rw [spin0]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      module
    rw [this, h1, h2, spin1, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    rw [this, sub_eq_add_neg]

theorem spin_casimir (n : ℕ) :
    ∑ i, spin n i * spin n i = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • (1 : Matrix _ _ ℂ) := by
  have hI : (-Complex.I / 2) * (-Complex.I / 2) = -1 / 4 := by
    linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
  have h1 : spin n 1 * spin n 1 = (-1 / 4 : ℂ) • ((up n - dn n) * (up n - dn n)) := by
    rw [spin1, smul_mul_smul_comm, hI]
  have h0 : spin n 0 * spin n 0 = (1 / 4 : ℂ) • ((up n + dn n) * (up n + dn n)) := by
    rw [spin0, smul_mul_smul_comm]; norm_num
  have : spin n 0 * spin n 0 + spin n 1 * spin n 1 = (1 / 2 : ℂ) • (up n * dn n + dn n * up n) := by
    rw [h0, h1]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  rw [Fin.sum_univ_three, this, up_dn, dn_up, spin2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add,
    ← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1; funext a; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring

theorem spinRelations : SpinRelations := fun n => ⟨spin_herm n, spin_comm n, spin_casimir n⟩

end XYGIN
