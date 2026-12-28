import Mathlib
import XYGIN.Defs

/-! The spin `n/2` matrices act on `x₀^(n-a) x₁^a` as the derivations extending the spin `1/2` matrices. -/

namespace XYGIN

open Matrix

/-- Normalisation `√(a! (n-a)!)`. -/
noncomputable def cf (n a : ℕ) : ℂ := (Real.sqrt ((a.factorial : ℝ) * ((n - a).factorial : ℝ)) : ℂ)

/-- `x₀^(n-a) x₁^a` in the orthonormal basis. -/
noncomputable def ev (n a : ℕ) : Fin (n + 1) → ℂ := fun r => if (r : ℕ) = a then cf n a else 0

theorem cf_ne (n a : ℕ) : cf n a ≠ 0 := by
  rw [cf, Complex.ofReal_ne_zero]; positivity

/-- The recursion that makes the ladder entries come out right. -/
theorem ladder_cf (n a : ℕ) (h : a + 1 ≤ n) : ladder n a * cf n (a + 1) = ((a : ℂ) + 1) * cf n a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : a + 1 + k - (a + 1) = k := by omega
  have e2 : a + 1 + k - a = k + 1 := by omega
  have e3 : ((a : ℝ) + 1) * (((a + 1 + k : ℕ) : ℝ) - a) * (((a + 1).factorial : ℝ) * (k.factorial : ℝ))
      = ((a : ℝ) + 1) ^ 2 * ((a.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [ladder, cf, cf, e1, e2, ← Complex.ofReal_mul, ← Real.sqrt_mul (by push_cast; ring_nf; positivity), e3,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast; ring

theorem ladder_cf' (n a : ℕ) (h : a + 1 ≤ n) : ladder n a * cf n a = ((n : ℂ) - a) * cf n (a + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : a + 1 + k - (a + 1) = k := by omega
  have e2 : a + 1 + k - a = k + 1 := by omega
  have e3 : ((a : ℝ) + 1) * (((a + 1 + k : ℕ) : ℝ) - a) * ((a.factorial : ℝ) * ((k + 1).factorial : ℝ))
      = ((k : ℝ) + 1) ^ 2 * (((a + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [ladder, cf, cf, e1, e2, ← Complex.ofReal_mul, ← Real.sqrt_mul (by push_cast; ring_nf; positivity), e3,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast; ring

theorem mulVec_ev (n a : ℕ) (h : a < n + 1) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (r : Fin (n + 1)) :
    (M *ᵥ ev n a) r = M r ⟨a, h⟩ * cf n a := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨a, h⟩]
  · simp [ev]
  · intro c _ hc
    have : (c : ℕ) ≠ a := fun e => hc (Fin.ext e)
    simp [ev, this]
  · simp

/-- `a` factors `x₁` and `b` factors `x₀`. -/
theorem spin_ev (n a b : ℕ) (h : a + b = n) (i : Fin 3) : spin n i *ᵥ ev n a =
    (a : ℂ) • (spin 1 i 0 1 • ev n (a - 1) + spin 1 i 1 1 • ev n a) +
    (b : ℂ) • (spin 1 i 0 0 • ev n a + spin 1 i 1 0 • ev n (a + 1)) := by
  funext r
  rw [mulVec_ev n a (by omega)]
  have hb : (n : ℂ) - a = b := by rw [← h]; push_cast; ring
  have l0 : ladder 1 0 = 1 := by simp [ladder]
  -- the two ladder identities, in the forms needed here
  have up : ∀ r : ℕ, r + 1 = a → ladder n r * cf n a = a * cf n (a - 1) := by
    intro r hr; subst hr; rw [ladder_cf n r (by omega)]; push_cast; simp
  have dn : a + 1 ≤ n → ladder n a * cf n a = b * cf n (a + 1) := fun h' => by rw [ladder_cf' n a h', hb]
  have hr := r.2
  have cases3 : (r : ℕ) + 1 = a ∨ a + 1 = r ∨ (r : ℕ) = a ∨ ((r : ℕ) + 1 ≠ a ∧ a + 1 ≠ r ∧ (r : ℕ) ≠ a) := by omega
  have a0 : (r : ℕ) = a - 1 → (r : ℕ) + 1 ≠ a → (a : ℂ) = 0 := fun h1 h2 => by
    have : a = 0 ∨ a ≠ 0 := by omega
    rcases this with h | h
    · simp [h]
    · omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev]
  fin_cases i
  · simp only [spin, Fin.zero_eta, Fin.mk_one, l0]
    rcases cases3 with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · have q1 : (r : ℕ) = a - 1 := by omega
      have q2 : (r : ℕ) ≠ a := by omega
      have q3 : (r : ℕ) ≠ a + 1 := by omega
      simp only [h1, ite_true, ← q1, q2, q3, ite_false]
      have := up r h1
      rw [← q1] at this
      simp [l0]; linear_combination (1 / 2 : ℂ) * this
    · have q1 : (r : ℕ) ≠ a - 1 := by omega
      have q2 : (r : ℕ) ≠ a := by omega
      have q3 : (r : ℕ) + 1 ≠ a := by omega
      have := dn (by omega)
      simp [q2, q3, h1.symm, l0, show a + 1 + 1 ≠ a by omega, show a + 1 ≠ a - 1 by omega]; linear_combination (1 / 2 : ℂ) * this
    · by_cases q : (r : ℕ) = a - 1
      · have := a0 q (by omega)
        simp [h1, this]
      · have q' : a ≠ a - 1 := by omega
        simp [h1, q']
    · by_cases q : (r : ℕ) = a - 1
      · have := a0 q h1
        simp [h1, h2, h3, Ne.symm h2, this]
      · simp [h1, h2, h3, Ne.symm h2, q]
  · simp only [spin, Fin.mk_one, l0]
    rcases cases3 with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · have q1 : (r : ℕ) = a - 1 := by omega
      have q2 : (r : ℕ) ≠ a := by omega
      have q3 : (r : ℕ) ≠ a + 1 := by omega
      simp only [h1, ite_true, ← q1, q2, q3, ite_false]
      have := up r h1
      rw [← q1] at this
      simp [l0]; linear_combination (-Complex.I / 2 : ℂ) * this
    · have q1 : (r : ℕ) ≠ a - 1 := by omega
      have q2 : (r : ℕ) ≠ a := by omega
      have q3 : (r : ℕ) + 1 ≠ a := by omega
      have := dn (by omega)
      simp [q2, q3, h1.symm, l0, show a + 1 + 1 ≠ a by omega, show a + 1 ≠ a - 1 by omega]; linear_combination (Complex.I / 2 : ℂ) * this
    · by_cases q : (r : ℕ) = a - 1
      · have := a0 q (by omega)
        simp [h1, this]
      · have q' : a ≠ a - 1 := by omega
        simp [h1, q']
    · by_cases q : (r : ℕ) = a - 1
      · have := a0 q h1
        simp [h1, h2, h3, Ne.symm h2, this]
      · simp [h1, h2, h3, Ne.symm h2, q]
  · simp only [spin, Matrix.diagonal_apply]
    by_cases h1 : (r : ℕ) = a
    · have q : r = ⟨a, by omega⟩ := Fin.ext h1
      simp [h1, q, ← hb]; ring
    · have q : r ≠ ⟨a, by omega⟩ := fun e => h1 (congrArg Fin.val e)
      simp [h1, q]

end XYGIN
