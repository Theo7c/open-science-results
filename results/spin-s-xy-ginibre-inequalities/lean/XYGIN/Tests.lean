import Mathlib
import XYGIN.Site

/-! Small sanity checks of the definitions. -/

namespace XYGIN

open Matrix Kronecker

/-- Spin 1/2 gives half the Pauli matrices. -/
example : spin 1 0 = !![0, 1 / 2; 1 / 2, 0] ∧ spin 1 1 = !![0, -Complex.I / 2; Complex.I / 2, 0] := ⟨s0, s1⟩

/-- With no sites `prodOp` is the identity, and power zero gives the identity. -/
example {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ) (i : Fin 3) : prodOp n i 0 = 1 := by
  ext a b
  simp only [prodOp, Pi.zero_apply, pow_zero, Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

/-- The positivity is not vacuous: the word `(σᶻ + σ̃ᶻ)²` at spin 1/2 has trace 8. -/
example : ((([Letter.zp, Letter.zp]).map (Letter.op 1)).prod).trace = 8 := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Letter.op, s2, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply]
  simp; norm_num

end XYGIN
