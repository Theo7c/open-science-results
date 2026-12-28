import Mathlib
import XYGIN.Rep

/-! The basis `p₊, p₋, q₊, q₋` of two spins 1/2, in which the four letters have nonnegative entries. -/

namespace XYGIN

open Matrix Kronecker
open scoped ComplexOrder

/-- `p₊, p₋, q₊, q₋` (columns), without the factor `1/√2`. -/
noncomputable def B0 : Matrix T2 (Fin 4) ℂ := fun q => ![![![1, 1, 0, 0], ![0, 0, 1, -1]], ![![0, 0, 1, 1], ![1, -1, 0, 0]]] q.1 q.2

/-- The inverse of `B0`. -/
noncomputable def W0 : Matrix (Fin 4) T2 ℂ := fun k q =>
  ![![![1/2, 0], ![0, 1/2]], ![![1/2, 0], ![0, -1/2]], ![![0, 1/2], ![1/2, 0]], ![![0, -1/2], ![1/2, 0]]] k q.1 q.2

theorem W0B0 : W0 * B0 = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> simp [W0, B0, Fin.sum_univ_two] <;> norm_num

theorem B0W0 : B0 * W0 = 1 := by
  rw [Matrix.mul_eq_one_comm_of_card_eq] <;> first | exact W0B0 | simp

theorem s0 : spin 1 0 = !![0, 1 / 2; 1 / 2, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, ladder]

theorem s1 : spin 1 1 = !![0, -Complex.I / 2; Complex.I / 2, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, ladder]

theorem s2 : spin 1 2 = !![1 / 2, 0; 0, -1 / 2] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin] <;> norm_num

/-- The letters: `X₊, X₋` in direction `i`, `Z₊, -Z₋` in direction `j`. -/
def good (i j : Fin 3) : Set (Fin 3 × ℂ × ℂ) := {(i, 1, 1), (i, 1, -1), (j, 1, 1), (j, -1, 1)}

theorem e0 : spin 1 0 0 0 = 0 ∧ spin 1 0 0 1 = 1 / 2 ∧ spin 1 0 1 0 = 1 / 2 ∧ spin 1 0 1 1 = 0 := by
  rw [s0]; simp

theorem e2 : spin 1 2 0 0 = 1 / 2 ∧ spin 1 2 0 1 = 0 ∧ spin 1 2 1 0 = 0 ∧ spin 1 2 1 1 = -1 / 2 := by
  rw [s2]; simp

/-- The four letters in the new basis. -/
def Nx (e : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, e, 0; 0, 0, 0, 1 - e; e, 0, 0, 0; 0, 1 - e, 0, 0]
def Nz (e : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![0, e, 0, 0; e, 0, 0, 0; 0, 0, 0, 1 - e; 0, 0, 1 - e, 0]

theorem cx1 : lett 1 (0, 1, 1) * B0 = B0 * Nx 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := e0
  ext ⟨a, a'⟩ b
  rw [Matrix.mul_apply, Matrix.mul_apply, sum4, Fin.sum_univ_four]
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> simp [lett, B0, Nx, h1, h2, h3, h4] <;> norm_num

theorem cx2 : lett 1 (0, 1, -1) * B0 = B0 * Nx 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := e0
  ext ⟨a, a'⟩ b
  rw [Matrix.mul_apply, Matrix.mul_apply, sum4, Fin.sum_univ_four]
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> simp [lett, B0, Nx, h1, h2, h3, h4] <;> norm_num

theorem cz1 : lett 1 (2, 1, 1) * B0 = B0 * Nz 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := e2
  ext ⟨a, a'⟩ b
  rw [Matrix.mul_apply, Matrix.mul_apply, sum4, Fin.sum_univ_four]
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> simp [lett, B0, Nz, h1, h2, h3, h4] <;> norm_num

theorem cz2 : lett 1 (2, -1, 1) * B0 = B0 * Nz 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := e2
  ext ⟨a, a'⟩ b
  rw [Matrix.mul_apply, Matrix.mul_apply, sum4, Fin.sum_univ_four]
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> simp [lett, B0, Nz, h1, h2, h3, h4] <;> norm_num

theorem canon {l : Fin 3 × ℂ × ℂ} (hl : l ∈ good 0 2) (a b : Fin 4) : 0 ≤ (W0 * lett 1 l * B0) a b := by
  have key : ∀ N : Matrix (Fin 4) (Fin 4) ℂ, lett 1 l * B0 = B0 * N → W0 * lett 1 l * B0 = N := by
    intro N h; rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, W0B0, Matrix.one_mul]
  rcases hl with rfl | rfl | rfl | rfl
  · rw [key _ cx1]; fin_cases a <;> fin_cases b <;> simp [Nx]
  · rw [key _ cx2]; fin_cases a <;> fin_cases b <;> simp [Nx]
  · rw [key _ cz1]; fin_cases a <;> fin_cases b <;> simp [Nz]
  · rw [key _ cz2]; fin_cases a <;> fin_cases b <;> simp [Nz]

end XYGIN
