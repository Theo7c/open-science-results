import Mathlib

/-!
# LCOAL: definitions and the final statement

Source: arXiv:2611.30994v2 (Albuquerque, Macedo, Ospina), Section 2 (the model) and Section 8 (second open question).
The recursion of the source (Proposition 2.2) is NOT assumed: the partition law is defined from the process itself, by its
sequence of events backwards in time.
Individuals are `0, 1, 2, ...`; a sample of size `n` is `{0, ..., n-1}`.
-/

namespace LCOAL

open MeasureTheory Finset

/-- Merger rate `λ_{b,m} = ∫ x^(m-2) (1-x)^(b-m) Λ(dx)`, for `2 ≤ m ≤ b`. -/
noncomputable def rate (Λ : Measure unitInterval) (b m : ℕ) : ℝ :=
  ∫ x, (x : ℝ) ^ (m - 2) * (1 - (x : ℝ)) ^ (b - m) ∂Λ

/-- Total event rate with `b` lineages: mergers, and mutation at rate `θ/2` on each lineage. -/
noncomputable def totalRate (Λ : Measure unitInterval) (θ : ℝ) (b : ℕ) : ℝ :=
  ∑ m ∈ Icc 2 b, (b.choose m : ℝ) * rate Λ b m + b * (θ / 2)

/-- `jump Λ θ k L π`: probability that, started from the lineages `L` (each one is the set of individuals it carries),
the process forms exactly the allelic classes `π`, within at most `k` events. The next event is
* a mutation of a given lineage `ℓ`, with probability `(θ/2) / total`: `ℓ` is removed and becomes a class;
* a merger of a given set `T` of at least two lineages, with probability `λ_{b,|T|} / total`, where `b = |L|`.
Every event removes at least one lineage, so `k = |L|` events are enough. -/
noncomputable def jump (Λ : Measure unitInterval) (θ : ℝ) : ℕ → Finset (Finset ℕ) → Finset (Finset ℕ) → ℝ
  | 0, L, π => if L = ∅ ∧ π = ∅ then 1 else 0
  | k + 1, L, π =>
    if L = ∅ then (if π = ∅ then 1 else 0)
    else (∑ ℓ ∈ L with ℓ ∈ π, θ / 2 * jump Λ θ k (L.erase ℓ) (π.erase ℓ)
        + ∑ T ∈ L.powerset with 2 ≤ T.card, rate Λ L.card T.card * jump Λ θ k (insert (T.biUnion id) (L \ T)) π)
      / totalRate Λ θ L.card

/-- `P(Π_n = π)` for the allelic partition of the sample `{0, ..., n-1}`. -/
noncomputable def law (Λ : Measure unitInterval) (θ : ℝ) (n : ℕ) (π : Finset (Finset ℕ)) : ℝ :=
  jump Λ θ n ((range n).image singleton) π

/-- All sets of subsets of `{0, ..., n-1}`; the partitions of the sample are among them. -/
def candidates (n : ℕ) : Finset (Finset (Finset ℕ)) := (range n).powerset.powerset

/-- Restriction to `{0, ..., n-1}` of a partition of `{0, ..., n}`: delete the individual `n`. -/
def restrict (n : ℕ) (σ : Finset (Finset ℕ)) : Finset (Finset ℕ) := (σ.image (·.erase n)).erase ∅

/-- `P(the new individual n joins the block B | Π_n = π)`, computed in the sample `{0, ..., n}`:
the partition restricts to `π`, and `B ∪ {n}` is a block. -/
noncomputable def joinProb (Λ : Measure unitInterval) (θ : ℝ) (n : ℕ) (π : Finset (Finset ℕ)) (B : Finset ℕ) : ℝ :=
  (∑ σ ∈ candidates (n + 1) with restrict n σ = π ∧ insert n B ∈ σ, law Λ θ (n + 1) σ) / law Λ θ n π

/-- `law` is a probability on partitions of the sample. -/
def IsLaw : Prop :=
  ∀ (Λ : Measure unitInterval) [IsFiniteMeasure Λ] (θ : ℝ), 0 < θ → ∀ n,
    (∀ π, 0 ≤ law Λ θ n π) ∧ (∑ π ∈ candidates n, law Λ θ n π = 1) ∧
    ∀ π, law Λ θ n π ≠ 0 → (∅ ∉ π ∧ (π : Set (Finset ℕ)).PairwiseDisjoint id ∧ π.biUnion id = range n)

/-- `Π_n` is the restriction of `Π_{n+1}`, so the denominator of `joinProb` is the probability of the condition. -/
def Consistent : Prop :=
  ∀ (Λ : Measure unitInterval) [IsFiniteMeasure Λ] (θ : ℝ), 0 < θ → ∀ n π,
    ∑ σ ∈ candidates (n + 1) with restrict n σ = π, law Λ θ (n + 1) σ = law Λ θ n π

/-- The published question, answered yes. The source's `n` is `n + 1` here, so `n ≥ 3` there is `n ≥ 2` here. -/
def Inequality : Prop :=
  ∀ (Λ : Measure unitInterval) [IsFiniteMeasure Λ], Λ ≠ 0 → ∀ θ : ℝ, 0 < θ → ∀ n, 2 ≤ n →
    ∀ π, 0 < law Λ θ n π → ∀ B ∈ π, ∀ j, {j} ∈ π → {j} ≠ B →
      (B.card : ℝ) * joinProb Λ θ n π {j} ≤ joinProb Λ θ n π B

/-- Equality for blocks of size at least 2 holds exactly for Kingman's coalescent. -/
def EqualityCase : Prop :=
  ∀ (Λ : Measure unitInterval) [IsFiniteMeasure Λ], Λ ≠ 0 → ∀ θ : ℝ, 0 < θ → ∀ n, 2 ≤ n →
    ∀ π, 0 < law Λ θ n π → ∀ B ∈ π, 2 ≤ B.card → ∀ j, {j} ∈ π → {j} ≠ B →
      (joinProb Λ θ n π B = (B.card : ℝ) * joinProb Λ θ n π {j} ↔ ∃ c : ENNReal, Λ = c • Measure.dirac 0)

/-- Everything to be proved. -/
def FullStatement : Prop := IsLaw ∧ Consistent ∧ Inequality ∧ EqualityCase

/-- Small check: one individual forms one class. -/
example (Λ : Measure unitInterval) : law Λ 1 1 {{0}} = 1 := by
  have h : ({{0}} : Finset (Finset ℕ)).powerset.filter (fun T => 2 ≤ T.card) = ∅ := by decide
  have e : (range 1).image (singleton : ℕ → Finset ℕ) = {{0}} := by decide
  simp only [law, jump, e, h]
  simp [totalRate, Finset.sum_filter]

end LCOAL
