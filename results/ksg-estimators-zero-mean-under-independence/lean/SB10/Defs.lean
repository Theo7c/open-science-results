import Mathlib

/-!
# Definitions: the two Kraskov–Stögbauer–Grassberger estimators

`N = n + 1` sample points. For a centre `i : Fin (n+1)` the other `n` points are
`i.succAbove j`, `j : Fin n`. `a j`, `b j` are the X- and Y-distances from the centre to point `j`,
and the joint distance is `max (a j) (b j)` (the max norm).
-/

namespace SB10

open Finset

variable {n : ℕ}

/-- The `k`-th smallest of the `n` numbers `d j` (`k = 1` is the smallest). It is only meaningful
for `1 ≤ k ≤ n`; outside that range it is `0` or the smallest value. -/
noncomputable def kth (k : ℕ) (d : Fin n → ℝ) : ℝ :=
  if h : k - 1 < n then d (Tuple.sort d ⟨k - 1, h⟩) else 0

/-- Joint distances. -/
noncomputable def joint (a b : Fin n → ℝ) : Fin n → ℝ := fun j => max (a j) (b j)

/-- Estimator 1: number of points with X-distance strictly below the `k`-th joint distance. -/
noncomputable def nX (k : ℕ) (a b : Fin n → ℝ) : ℕ := #{j | a j < kth k (joint a b)}

/-- Estimator 1: the same for Y. -/
noncomputable def nY (k : ℕ) (a b : Fin n → ℝ) : ℕ := #{j | b j < kth k (joint a b)}

/-- The `k` nearest neighbours in the joint distance: every point within the `k`-th joint distance,
so exactly `k` points when the joint distances are distinct. -/
noncomputable def nbrs (k : ℕ) (a b : Fin n → ℝ) : Finset (Fin n) :=
  {j | joint a b j ≤ kth k (joint a b)}

/-- Largest value of `f` on `s` (`0` if `s` is empty, which does not occur for `1 ≤ k ≤ n`). -/
noncomputable def maxOn (s : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else 0

/-- Estimator 2: number of points with X-distance at most `eₓ`, the largest X-distance among the
`k` nearest neighbours. -/
noncomputable def mX (k : ℕ) (a b : Fin n → ℝ) : ℕ := #{j | a j ≤ maxOn (nbrs k a b) a}

/-- Estimator 2: the same for Y. -/
noncomputable def mY (k : ℕ) (a b : Fin n → ℝ) : ℕ := #{j | b j ≤ maxOn (nbrs k a b) b}

/-- The digamma function at a natural number (Mathlib's `Complex.digamma`, real part). -/
noncomputable def psi (m : ℕ) : ℝ := (Complex.digamma m).re

/-- Harmonic numbers as reals. -/
noncomputable def H (m : ℕ) : ℝ := ∑ t ∈ range m, ((t : ℝ) + 1)⁻¹

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Distances from centre `i` to the other points. -/
noncomputable def dist' {G : Type*} [NormedAddCommGroup G] (x : Fin (n + 1) → G)
    (i : Fin (n + 1)) : Fin n → ℝ := fun j => ‖x (i.succAbove j) - x i‖

/-- The first estimator, eq. (8), evaluated on one sample of `N = n + 1` points. -/
noncomputable def ksg1 (k : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) : ℝ :=
  psi k + psi (n + 1) - ((n : ℝ) + 1)⁻¹ *
    ∑ i, (psi (nX k (dist' x i) (dist' y i) + 1) + psi (nY k (dist' x i) (dist' y i) + 1))

/-- The second estimator, eq. (9), evaluated on one sample of `N = n + 1` points. -/
noncomputable def ksg2 (k : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) : ℝ :=
  psi k - 1 / (k : ℝ) + psi (n + 1) - ((n : ℝ) + 1)⁻¹ *
    ∑ i, (psi (mX k (dist' x i) (dist' y i)) + psi (mY k (dist' x i) (dist' y i)))

/-- No distance ties round any centre (Assumption T, for one sample): for each `i` the `2n` numbers
`a j`, `b j` are all different. -/
def NoTies (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) : Prop :=
  ∀ i, Function.Injective (Sum.elim (dist' x i) (dist' y i))

/-- The hypothesis of Corollary 2: X-distances from centre `i` and Y-distances from any centre `l`
are all different. -/
def NoTiesCross (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) : Prop :=
  ∀ i l, Function.Injective (Sum.elim (dist' x i) (dist' y l))

end SB10
