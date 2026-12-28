import Mathlib

/-!
# DHEQ: definitions and statements

`n = N + 1` strategies (`N ≥ 1`), `d` players, `m = d - 1`.
Everything is about the real random object: Gaussian coefficients, the actual set of zeros, and the
expected number of its elements, an integral with values in `[0, ∞]`. No integral formula for the
expected number is used in any definition.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DHEQ

/-- Exponents `k ∈ ℕⁿ` (`n = N + 1`) with `k₁ + … + k_n = m`. -/
abbrev Idx (N m : ℕ) : Type := {k : Fin (N + 1) → ℕ // k ∈ Finset.piAntidiag Finset.univ m}

/-- Coefficients `β^i_k`, `i = 1..N`. -/
abbrev Coef (N m : ℕ) : Type := Fin N → Idx N m → ℝ

/-- The forms `∑_{|k|=m} β^i_k M(k) x^k` in `n` variables, `M(k) = m!/(k₁!…k_n!)`. -/
noncomputable def form {N m : ℕ} (β : Coef N m) (x : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Idx N m, β i k * (Nat.multinomial Finset.univ k.1 : ℝ) * ∏ j, x j ^ k.1 j

/-- `t ↦ (t₁, …, t_N, 1)`. -/
def ext {N : ℕ} (t : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.snoc t 1

/-- The open orthant `(0,∞)^N`. -/
def orth (N : ℕ) : Set (Fin N → ℝ) := {t | ∀ i, 0 < t i}

/-- The zeros `t ∈ (0,∞)^N` of system (1). -/
def zeros {N m : ℕ} (β : Coef N m) : Set (Fin N → ℝ) := {t | t ∈ orth N ∧ ∀ i, form β (ext t) i = 0}

/-- The open simplex of frequency vectors. -/
def simplex (N : ℕ) : Set (Fin (N + 1) → ℝ) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j = 1}

/-- Internal equilibria as frequency vectors `x` (`t_i = x_i / x_n`, see `equilibria_eq_image`). -/
def equilibria {N m : ℕ} (β : Coef N m) : Set (Fin (N + 1) → ℝ) :=
  {x | x ∈ simplex N ∧ ∀ i, form β x i = 0}

/-- Model (A): all `β^i_k` independent `N(0,1)`. -/
noncomputable def lawA (N m : ℕ) : Measure (Coef N m) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- Model (B), the payoffs: all `α^i_k`, `i = 1..n`, independent `N(a, σ²)`. -/
noncomputable def lawPay (N m : ℕ) (a : ℝ) (σ : ℝ≥0) : Measure (Fin (N + 1) → Idx N m → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal a (σ ^ 2)

/-- Model (B): `β^i_k = α^i_k - α^n_k`. -/
def diff {N m : ℕ} (α : Fin (N + 1) → Idx N m → ℝ) : Coef N m :=
  fun i k => α i.castSucc k - α (Fin.last N) k

/-- Expected number of zeros `t ∈ A`, model (A), `d` players. -/
noncomputable def cntA (N d : ℕ) (A : Set (Fin N → ℝ)) : ℝ≥0∞ :=
  ∫⁻ β, ((zeros β ∩ A).encard : ℝ≥0∞) ∂lawA N (d - 1)

/-- Expected number of zeros `t ∈ A`, model (B). -/
noncomputable def cntB (N : ℕ) (a : ℝ) (σ : ℝ≥0) (d : ℕ) (A : Set (Fin N → ℝ)) : ℝ≥0∞ :=
  ∫⁻ α, ((zeros (diff α) ∩ A).encard : ℝ≥0∞) ∂lawPay N (d - 1) a σ

/-- Expected number of equilibria `x ∈ A`, model (A). -/
noncomputable def eqA (N d : ℕ) (A : Set (Fin (N + 1) → ℝ)) : ℝ≥0∞ :=
  ∫⁻ β, ((equilibria β ∩ A).encard : ℝ≥0∞) ∂lawA N (d - 1)

/-- Expected number of equilibria `x ∈ A`, model (B). -/
noncomputable def eqB (N : ℕ) (a : ℝ) (σ : ℝ≥0) (d : ℕ) (A : Set (Fin (N + 1) → ℝ)) : ℝ≥0∞ :=
  ∫⁻ α, ((equilibria (diff α) ∩ A).encard : ℝ≥0∞) ∂lawPay N (d - 1) a σ

/-- The scale `((d-1)/2)^{(n-1)/2}`. -/
noncomputable def scale (N d : ℕ) : ℝ := (((d : ℝ) - 1) / 2) ^ ((N : ℝ) / 2)

/-- `C_n = √n (e√n)^{(n-1)/2}`. -/
noncomputable def Cn (N : ℕ) : ℝ :=
  √((N : ℝ) + 1) * (Real.exp 1 * √((N : ℝ) + 1)) ^ ((N : ℝ) / 2)

/-- The limit density `Γ(n/2) π^{-n/2} (t₁…t_N)^{-1/2} (1+t₁+…+t_N)^{-n/2}`. -/
noncomputable def limDens (N : ℕ) (t : Fin N → ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) + 1) / 2) * Real.pi ^ (-(((N : ℝ) + 1) / 2)) *
    (∏ i, t i) ^ (-(1 / 2) : ℝ) * (1 + ∑ i, t i) ^ (-(((N : ℝ) + 1) / 2))

/-- `Dir(1/2,…,1/2)` as a measure on `ℝⁿ`: density `Γ(n/2) π^{-n/2} (y₁…y_N (1-∑y))^{-1/2}` in the
first `N` coordinates `y` of a point of the open simplex. -/
noncomputable def dirHalf (N : ℕ) : Measure (Fin (N + 1) → ℝ) :=
  ((volume.restrict {y : Fin N → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}).withDensity fun y =>
    ENNReal.ofReal (Real.Gamma (((N : ℝ) + 1) / 2) * Real.pi ^ (-(((N : ℝ) + 1) / 2)) *
      ((∏ i, y i) * (1 - ∑ i, y i)) ^ (-(1 / 2) : ℝ))).map
    fun y => (Fin.snoc y (1 - ∑ i, y i) : Fin (N + 1) → ℝ)

/-- Part 1, sharp limit: `E(n,d) / ((d-1)/2)^{(n-1)/2} → 1`. -/
def Part1 (N : ℕ) (cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞) : Prop :=
  Tendsto (fun d => cnt d Set.univ / ENNReal.ofReal (scale N d)) atTop (𝓝 1)

/-- Part 2: two-sided bounds for all `d ≥ 2`, and `ln E / ln (d-1) → (n-1)/2`. -/
def Part2 (N : ℕ) (cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
    ENNReal.ofReal (c * ((d : ℝ) - 1) ^ ((N : ℝ) / 2)) ≤ cnt d Set.univ) ∧
  (∀ d : ℕ, 2 ≤ d → cnt d Set.univ ≤ ENNReal.ofReal (Cn N * ((d : ℝ) - 1) ^ ((N : ℝ) / 2))) ∧
  Tendsto (fun d : ℕ => Real.log (cnt d Set.univ).toReal / Real.log ((d : ℝ) - 1)) atTop
    (𝓝 ((N : ℝ) / 2))

/-- `f` is the density of the zeros on the open orthant: `f` is continuous there, and for every
Borel set `A` of the orthant the expected number of zeros in `A` is `∫_A f`. (Such an `f` is unique
on the orthant, see `IsDensity.unique`.) -/
def IsDensity (N : ℕ) (cnt : Set (Fin N → ℝ) → ℝ≥0∞) (f : (Fin N → ℝ) → ℝ) : Prop :=
  ContinuousOn f (orth N) ∧ (∀ t ∈ orth N, 0 ≤ f t) ∧
    ∀ A, MeasurableSet A → A ⊆ orth N → cnt A = ∫⁻ t in A, ENNReal.ofReal (f t)

/-- Part 3: the density exists for every `d ≥ 2`; at each fixed `t` it has the stated limit, and
`f_{n,d}(t) ≍ (d-1)^{(n-1)/2}` with constants depending on `t`. -/
def Part3 (N : ℕ) (cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞) : Prop :=
  (∀ d, 2 ≤ d → ∃ f, IsDensity N (cnt d) f) ∧
  ∀ f : ℕ → (Fin N → ℝ) → ℝ, (∀ d, 2 ≤ d → IsDensity N (cnt d) (f d)) → ∀ t ∈ orth N,
    Tendsto (fun d => f d t / scale N d) atTop (𝓝 (limDens N t)) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      c * ((d : ℝ) - 1) ^ ((N : ℝ) / 2) ≤ f d t ∧ f d t ≤ C * ((d : ℝ) - 1) ^ ((N : ℝ) / 2)

/-- Part 4: for every Borel `A` in the open simplex, the normalised expected number of equilibria
in `A` tends to `Dir(1/2,…,1/2)(A)`. -/
def Part4 (N : ℕ) (eq : ℕ → Set (Fin (N + 1) → ℝ) → ℝ≥0∞) : Prop :=
  ∀ A, MeasurableSet A → A ⊆ simplex N →
    Tendsto (fun d => eq d A / ENNReal.ofReal (scale N d)) atTop (𝓝 (dirHalf N A))

/-- Step 7 (optional extra): `f_{n,d}(0⁺) = Γ(n/2) π^{-n/2} (d-1)^{n-1}`, and no bound
`f_{n,d}(t) ≤ C (d-1)^{(n-1)/2}` holds with `C` independent of `t` and `d`. -/
def Step7 (N : ℕ) (cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞) : Prop :=
  ∀ f : ℕ → (Fin N → ℝ) → ℝ, (∀ d, 2 ≤ d → IsDensity N (cnt d) (f d)) →
    (∀ d, 2 ≤ d → Tendsto (f d) (𝓝[orth N] 0)
      (𝓝 (Real.Gamma (((N : ℝ) + 1) / 2) * Real.pi ^ (-(((N : ℝ) + 1) / 2)) *
        ((d : ℝ) - 1) ^ N))) ∧
    ¬ ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ t ∈ orth N, f d t ≤ C * ((d : ℝ) - 1) ^ ((N : ℝ) / 2)

/-- The whole Theorem (parts 1 to 4) for `n = N + 1` strategies in models (A) and (B). -/
def Statement (N : ℕ) : Prop :=
  (Part1 N (cntA N) ∧ Part2 N (cntA N) ∧ Part3 N (cntA N) ∧ Part4 N (eqA N)) ∧
  ∀ (a : ℝ) (σ : ℝ≥0), σ ≠ 0 →
    Part1 N (cntB N a σ) ∧ Part2 N (cntB N a σ) ∧ Part3 N (cntB N a σ) ∧ Part4 N (eqB N a σ)

/-! ### Sanity checks -/

example : Fintype.card (Idx 1 3) = 4 := by simp [Idx]; decide

/-- `n = 2`, `d = 2`: the system is `b₀ t + b₁ = 0`. -/
example (β : Coef 1 1) (t : Fin 1 → ℝ) : form β (ext t) 0 =
    β 0 ⟨![1, 0], by simp⟩ * t 0 + β 0 ⟨![0, 1], by simp⟩ := by
  have h : (Finset.univ : Finset (Idx 1 1)) = {⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩} := by decide
  rw [form, h, Finset.sum_pair (by decide)]
  simp [Nat.multinomial, Fin.prod_univ_two, Fin.sum_univ_two, ext, Fin.snoc]

end DHEQ
