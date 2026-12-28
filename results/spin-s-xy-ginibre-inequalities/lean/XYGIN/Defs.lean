import Mathlib

/-!
# XYGIN: definitions and the final statement

Sources: P. A. Pearce, J. L. Monroe, J. Phys. A 12 (1979) L175, inequality (8) and the conjecture on p. L177;
C. Benassi, B. Lees, D. Ueltschi, arXiv:1510.03215v3, Section 1 (spin operators, Hamiltonian, Gibbs state, Schwinger functions).
Spin `S = n/2`, on the space with basis `Fin (n+1)`; basis vector `a` has third component `n/2 - a`.
-/

namespace XYGIN

open Matrix Kronecker
open scoped ComplexOrder

/-- `√((a+1)(n-a))`: the entry of the raising operator from basis vector `a+1` to `a`. -/
noncomputable def ladder (n a : ℕ) : ℂ := (Real.sqrt (((a : ℝ) + 1) * ((n : ℝ) - a)) : ℂ)

/-- The usual spin operators `S¹, S², S³` (`i = 0, 1, 2`) for spin `n/2`. -/
noncomputable def spin (n : ℕ) (i : Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  match i with
  | 0 => fun a b => if (a : ℕ) + 1 = b then ladder n a / 2 else if (b : ℕ) + 1 = a then ladder n b / 2 else 0
  | 1 => fun a b => if (a : ℕ) + 1 = b then -Complex.I * ladder n a / 2
      else if (b : ℕ) + 1 = a then Complex.I * ladder n b / 2 else 0
  | 2 => Matrix.diagonal fun a => (n : ℂ) / 2 - (a : ℕ)

/-- They are the usual ones: Hermitian, `[S¹,S²] = iS³` and cyclic, `(S¹)² + (S²)² + (S³)² = S(S+1)`. -/
def SpinRelations : Prop :=
  ∀ n, (∀ i, (spin n i).IsHermitian) ∧
    (∀ i, spin n i * spin n (i + 1) - spin n (i + 1) * spin n i = Complex.I • spin n (i + 2)) ∧
    ∑ i, spin n i * spin n i = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • (1 : Matrix _ _ ℂ)

/-- The four one-site factors of Pearce and Monroe's (8), with `σ = S⁻¹ ·` spin operator and a second copy `σ̃`. -/
inductive Letter | zp | zm | xp | xm

/-- `σᶻ + σ̃ᶻ`, `σᶻ - σ̃ᶻ`, `σ̃ˣ + σˣ`, `σ̃ˣ - σˣ`. -/
noncomputable def Letter.op (n : ℕ) : Letter → Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  let σ (i : Fin 3) := ((n : ℂ) / 2)⁻¹ • spin n i
  fun
  | .zp => σ 2 ⊗ₖ 1 + 1 ⊗ₖ σ 2
  | .zm => σ 2 ⊗ₖ 1 - 1 ⊗ₖ σ 2
  | .xp => 1 ⊗ₖ σ 0 + σ 0 ⊗ₖ 1
  | .xm => 1 ⊗ₖ σ 0 - σ 0 ⊗ₖ 1

/-- Pearce and Monroe's inequality (8) for every spin `n/2 ≥ 1/2` and every product of the four factors. -/
def Inequality8 : Prop := ∀ n, 1 ≤ n → ∀ w : List Letter, 0 ≤ ((w.map (Letter.op n)).prod).trace

section Model

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ)

/-- Operators on the tensor product over the sites `x ∈ Λ` of the spin `n x / 2` spaces. -/
abbrev Op := Matrix (∀ x, Fin (n x + 1)) (∀ x, Fin (n x + 1)) ℂ

/-- `∏_x (Sⁱ_x)^(m x)`, as a tensor product of one-site matrices. Taking `m` to be the indicator of `A ⊆ Λ` gives
`∏_{x ∈ A} Sⁱ_x`. -/
noncomputable def prodOp (i : Fin 3) (m : Λ → ℕ) : Op n := fun a b => ∏ x, (spin (n x) i ^ m x) (a x) (b x)

/-- `H = -∑_{m ∈ F} (Jᵢ(m) Sⁱ_m + Jⱼ(m) Sʲ_m)`. -/
noncomputable def ham (i j : Fin 3) (F : Finset (Λ → ℕ)) (Ji Jj : (Λ → ℕ) → ℝ) : Op n :=
  -∑ m ∈ F, ((Ji m : ℂ) • prodOp n i m + (Jj m : ℂ) • prodOp n j m)

/-- `e^{-tH}`. -/
noncomputable def expH (H : Op n) (t : ℝ) : Op n := NormedSpace.exp ((-t : ℂ) • H)

/-- Gibbs state `⟨a⟩ = Tr(a e^{-βH}) / Tr e^{-βH}`. -/
noncomputable def gibbs (H : Op n) (β : ℝ) (a : Op n) : ℂ := (a * expH n H β).trace / (expH n H β).trace

/-- Schwinger function `⟨a;b⟩_s = Tr(a e^{-sβH} b e^{-(1-s)βH}) / Tr e^{-βH}`. -/
noncomputable def schwinger (H : Op n) (β s : ℝ) (a b : Op n) : ℂ :=
  (a * expH n H (s * β) * b * expH n H ((1 - s) * β)).trace / (expH n H β).trace

end Model

/-- The Ginibre-type inequalities for the ferromagnetic XY model in any two different spin directions `i, j`, on any finite
set of sites, with any spins, any finite family of nonnegative many-body couplings and any positive temperature.
`0 ≤ z` for a complex number says that `z` is real and nonnegative. -/
def Correlations : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ) (i j : Fin 3), i ≠ j →
  ∀ (F : Finset (Λ → ℕ)) (Ji Jj : (Λ → ℕ) → ℝ), (∀ m, 0 ≤ Ji m) → (∀ m, 0 ≤ Jj m) → ∀ β : ℝ, 0 < β →
    let H := ham n i j F Ji Jj
    (∀ k, 0 ≤ gibbs n H β (prodOp n i k)) ∧
    ∀ k l, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ schwinger n H β s (prodOp n i k) (prodOp n i l) - gibbs n H β (prodOp n i k) * gibbs n H β (prodOp n i l) ∧
      schwinger n H β s (prodOp n i k) (prodOp n j l) - gibbs n H β (prodOp n i k) * gibbs n H β (prodOp n j l) ≤ 0

/-- Monotonicity in the couplings: `⟨Sⁱ_k⟩` does not decrease when couplings in direction `i` grow and couplings in
direction `j` shrink. -/
def Monotonicity : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ) (i j : Fin 3), i ≠ j →
  ∀ (F : Finset (Λ → ℕ)) (Ji Jj Ji' Jj' : (Λ → ℕ) → ℝ), (∀ m, 0 ≤ Ji m) → (∀ m, 0 ≤ Jj' m) →
    (∀ m, Ji m ≤ Ji' m) → (∀ m, Jj' m ≤ Jj m) → ∀ β : ℝ, 0 < β → ∀ k,
      gibbs n (ham n i j F Ji Jj) β (prodOp n i k) ≤ gibbs n (ham n i j F Ji' Jj') β (prodOp n i k)

/-- Everything to be proved. -/
def FullStatement : Prop := SpinRelations ∧ Inequality8 ∧ Correlations ∧ Monotonicity

/-- Small check: spin 1/2 gives half the Pauli matrix `σᶻ`. -/
example : spin 1 2 = !![1 / 2, 0; 0, -1 / 2] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin] <;> norm_num

end XYGIN
