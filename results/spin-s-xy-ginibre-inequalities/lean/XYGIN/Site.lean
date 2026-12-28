import Mathlib
import XYGIN.RepTrace
import XYGIN.Canon

/-! One-site positivity (Theorem A of the written proof), for any two different spin directions. -/

namespace XYGIN

open Matrix Kronecker
open scoped ComplexOrder

theorem m2 {a b c d a' b' c' d' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem mm {a b c d e f g h a' b' c' d' e' f' g' h' : ℂ} (h1 : a * e + b * g = a' * e' + b' * g')
    (h2 : a * f + b * h = a' * f' + b' * h') (h3 : c * e + d * g = c' * e' + d' * g')
    (h4 : c * f + d * h = c' * f' + d' * h') :
    !![a, b; c, d] * !![e, f; g, h] = !![a', b'; c', d'] * !![e', f'; g', h'] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, h1, h2, h3, h4]

/-- The two directions `i, j` can be rotated to `0, 2`. -/
theorem rot (i j : Fin 3) (h : i ≠ j) : ∃ u v : Matrix (Fin 2) (Fin 2) ℂ, v * u = 1 ∧
    v * spin 1 i * u = spin 1 0 ∧ v * spin 1 j * u = spin 1 2 := by
  have key : ∀ u v : Matrix (Fin 2) (Fin 2) ℂ, v * u = 1 → spin 1 i * u = u * spin 1 0 → spin 1 j * u = u * spin 1 2 →
      ∃ u v : Matrix (Fin 2) (Fin 2) ℂ, v * u = 1 ∧ v * spin 1 i * u = spin 1 0 ∧ v * spin 1 j * u = spin 1 2 :=
    fun u v h1 h2 h3 => ⟨u, v, h1, by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.one_mul],
      by rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h1, Matrix.one_mul]⟩
  have hI := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at h key ⊢
  · refine key !![1, Complex.I; Complex.I, 1] !![1/2, -Complex.I/2; -Complex.I/2, 1/2] ?_ ?_ ?_ <;>
    · clear key
      first
        | (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply m2 <;> grind)
        | (simp only [s0, s1, s2]; refine mm ?_ ?_ ?_ ?_ <;> grind)
  · refine key 1 1 ?_ ?_ ?_ <;> simp
  · refine key !![1, -Complex.I; 1, Complex.I] !![1/2, 1/2; Complex.I/2, -Complex.I/2] ?_ ?_ ?_ <;>
    · clear key
      first
        | (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply m2 <;> grind)
        | (simp only [s0, s1, s2]; refine mm ?_ ?_ ?_ ?_ <;> grind)
  · refine key !![1, 0; 0, Complex.I] !![1, 0; 0, -Complex.I] ?_ ?_ ?_ <;>
    · clear key
      first
        | (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply m2 <;> grind)
        | (simp only [s0, s1, s2]; refine mm ?_ ?_ ?_ ?_ <;> grind)
  · refine key !![1, 1; 1, -1] !![1/2, 1/2; 1/2, -1/2] ?_ ?_ ?_ <;>
    · clear key
      first
        | (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply m2 <;> grind)
        | (simp only [s0, s1, s2]; refine mm ?_ ?_ ?_ ?_ <;> grind)
  · refine key !![1, 1; Complex.I, -Complex.I] !![1/2, -Complex.I/2; 1/2, Complex.I/2] ?_ ?_ ?_ <;>
    · clear key
      first
        | (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply m2 <;> grind)
        | (simp only [s0, s1, s2]; refine mm ?_ ?_ ?_ ?_ <;> grind)

theorem good_basis (i j : Fin 3) (h : i ≠ j) : ∃ (W : Matrix (Fin 4) T2 ℂ) (W' : Matrix T2 (Fin 4) ℂ),
    W * W' = 1 ∧ W' * W = 1 ∧ ∀ l ∈ good i j, ∀ a b, 0 ≤ (W * lett 1 l * W') a b := by
  obtain ⟨u, v, hvu, h1, h2⟩ := rot i j h
  have huv : u * v = 1 := mul_eq_one_comm.1 hvu
  refine ⟨W0 * (v ⊗ₖ v), (u ⊗ₖ u) * B0, ?_, ?_, ?_⟩
  · calc _ = W0 * ((v ⊗ₖ v) * (u ⊗ₖ u)) * B0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← Matrix.mul_kronecker_mul, hvu, Matrix.one_kronecker_one, Matrix.mul_one, W0B0]
  · calc _ = (u ⊗ₖ u) * (B0 * W0) * (v ⊗ₖ v) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [B0W0, Matrix.mul_one, ← Matrix.mul_kronecker_mul, huv, Matrix.one_kronecker_one]
  · have conj : ∀ (i k : Fin 3) (a b : ℂ), v * spin 1 i * u = spin 1 k →
        W0 * (v ⊗ₖ v) * lett 1 (i, a, b) * ((u ⊗ₖ u) * B0) = W0 * lett 1 (k, a, b) * B0 := by
      intro i k a b hk
      have : (v ⊗ₖ v) * lett 1 (i, a, b) * (u ⊗ₖ u) = lett 1 (k, a, b) := by
        simp only [lett, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
          hk, Matrix.mul_one, hvu]
      rw [← this]; simp only [Matrix.mul_assoc]
    intro l hl a b
    rcases hl with rfl | rfl | rfl | rfl
    · rw [conj i 0 _ _ h1]; exact canon (by simp [good]) a b
    · rw [conj i 0 _ _ h1]; exact canon (by simp [good]) a b
    · rw [conj j 2 _ _ h2]; exact canon (by simp [good]) a b
    · rw [conj j 2 _ _ h2]; exact canon (by simp [good]) a b

/-- **Theorem A**, for every spin and every pair of different directions. -/
theorem trace_word (n : ℕ) (i j : Fin 3) (h : i ≠ j) (w : List (Fin 3 × ℂ × ℂ)) (hw : ∀ l ∈ w, l ∈ good i j) :
    0 ≤ (w.map (lett n)).prod.trace := by
  obtain ⟨W, W', h1, h2, h3⟩ := good_basis i j h
  rw [trace_identity, sub_nonneg, ← ptr_change W W' h1 h2, ← ptr_change W W' h1 h2]
  refine ptr_mono ?_ 0 n
  intro T hT a b
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hS
  exact h3 l (hw l hl) a b

end XYGIN
