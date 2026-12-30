/-
Objects of Spence–Kamm–Song (arXiv:1510.05631v2): Ξ-coalescent block-counting rates
(Schweinsberg's paintbox formula), the class 𝒳, and the factorisation Q = U E U⁻¹.
-/
import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace XiZeros

/-- A point of the simplex: frequencies `x₀, x₁, …` (the order plays no role). -/
abbrev Freq := ℕ → ℝ≥0

/-- `∑ xᵢ` -/
noncomputable def total (x : Freq) : ℝ≥0∞ := ∑' i, (x i : ℝ≥0∞)

/-- `∑ xᵢ²` -/
noncomputable def sq (x : Freq) : ℝ≥0∞ := ∑' i, (x i : ℝ≥0∞) ^ 2

/-- Paintbox: a block gets colour `i` with probability `xᵢ`, and no colour ("dust")
with probability `1 - ∑ xᵢ`. -/
noncomputable def weight (x : Freq) : Option ℕ → ℝ≥0∞
  | none => 1 - total x
  | some i => x i

/-- Probability of a colouring of `b` blocks (independent colours). -/
noncomputable def prob (x : Freq) {b : ℕ} (c : Fin b → Option ℕ) : ℝ≥0∞ := ∏ t, weight x (c t)

/-- Two blocks merge iff they have the same label: the colour if any, else their own index. -/
def label {b : ℕ} (c : Fin b → Option ℕ) (t : Fin b) : ℕ ⊕ Fin b := (c t).elim (Sum.inr t) Sum.inl

/-- Number of blocks after the merger described by the colouring `c`. -/
def nblocks {b : ℕ} (c : Fin b → Option ℕ) : ℕ := (Finset.univ.image (label c)).card

/-- Probability, under the paintbox `x`, of the set `E` of colourings. -/
noncomputable def pbox (x : Freq) (b : ℕ) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    ℝ≥0∞ := ∑' c, if E c then prob x c else 0

/-- A finite measure `Ξ` on the simplex, split as `Ξ = κ δ₀ + ν` where `ν` has no atom at `0`. -/
structure Xi where
  kingman : ℝ≥0
  nu : Measure Freq
  finite : IsFiniteMeasure nu
  simplex : ∀ᵐ x ∂nu, total x ≤ 1
  nonzero : ∀ᵐ x ∂nu, x ≠ 0

attribute [instance] Xi.finite

/-- `∫ P_x(E) / ∑xᵢ² ν(dx)` -/
noncomputable def Xi.ev (Ξ : Xi) (b : ℕ) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    ℝ≥0∞ := ∫⁻ x, pbox x b E / sq x ∂Ξ.nu

/-- `q b j` (`j < b`): total rate at which `b` blocks become `j` blocks.  The first term is
the Kingman part (each pair merges at rate `κ`), the second Schweinsberg's paintbox integral. -/
noncomputable def Xi.q (Ξ : Xi) (b j : ℕ) : ℝ :=
  (if j + 1 = b then (Ξ.kingman : ℝ) * (b.choose 2 : ℝ) else 0)
    + (Ξ.ev b (fun c => nblocks c = j)).toReal

/-- The class 𝒳: all pairwise-merger rates `Q_{k,k-1}` are positive. -/
def Xi.InClass (Ξ : Xi) : Prop := ∀ k, 2 ≤ k → 0 < Ξ.q k (k - 1)

/-- Total rate of leaving `b` blocks, `λ_b`. -/
noncomputable def lam (q : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, q i j

/-- The `n × n` rate matrix `Q` of the block-counting process (index `i` = `i+1` blocks). -/
noncomputable def Qmat (q : ℕ → ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if j < i then q (i.val + 1) (j.val + 1) else if i = j then -lam q (i.val + 1) else 0

/-- `U` is unit lower triangular and `Q = U E U⁻¹` with `E` the diagonal of `Q`
(Lemma 2.5 of the paper). -/
structure IsFactor (q : ℕ → ℕ → ℝ) (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) : Prop where
  unit_diag : ∀ i, U i i = 1
  lower : ∀ i j, i < j → U i j = 0
  factor : Qmat q n = U * Matrix.diagonal (fun i => Qmat q n i i) * U⁻¹

/-- Number of zeros in the first column of `U⁻¹`. -/
noncomputable def zeroCount {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, j.val = 0 → U⁻¹ i j = 0)).card

end XiZeros
