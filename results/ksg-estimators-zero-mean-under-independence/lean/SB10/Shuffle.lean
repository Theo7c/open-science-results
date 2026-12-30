import SB10.Core

/-!
# Corollary 2: the average over all shuffles of one fixed sample is exactly zero
-/

namespace SB10

open Finset Equiv

variable {n : ℕ}

lemma psi_succ (m : ℕ) : psi (m + 1) = H m - Real.eulerMascheroniConstant := by
  unfold psi H
  push_cast
  rw [Complex.digamma_nat_add_one, Complex.sub_re, Complex.ratCast_re, Complex.ofReal_re]
  simp [harmonic]

lemma psi_pos {m : ℕ} (hm : 1 ≤ m) : psi m = H (m - 1) - Real.eulerMascheroniConstant := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  exact psi_succ _

/-- A permutation of the `n + 1` points that sends `i` to `l` and matches the others by `π`. -/
def extend (i l : Fin (n + 1)) (π : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans (π.optionCongr.trans (finSuccEquiv' l).symm)

lemma extend_self (i l : Fin (n + 1)) (π : Perm (Fin n)) : extend i l π i = l := by
  simp [extend]

lemma extend_succAbove (i l : Fin (n + 1)) (π : Perm (Fin n)) (j : Fin n) :
    extend i l π (i.succAbove j) = l.succAbove (π j) := by
  simp [extend]

/-- Every permutation of the sample is uniquely of that form. -/
lemma sum_perm_eq (i : Fin (n + 1)) (f : Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ l, ∑ π : Perm (Fin n), f (extend i l π) := by
  have inj : Function.Injective (fun p : Fin (n + 1) × Perm (Fin n) => extend i p.1 p.2) := by
    rintro ⟨l, π⟩ ⟨l', π'⟩ h
    simp only at h
    have hl : l = l' := by
      have := congrArg (fun σ : Perm (Fin (n + 1)) => σ i) h
      simpa [extend_self] using this
    subst hl
    have hπ : π = π' := by
      refine Equiv.ext fun j => ?_
      have := congrArg (fun σ : Perm (Fin (n + 1)) => σ (i.succAbove j)) h
      simpa [extend_succAbove] using this
    rw [hπ]
  have bij := (Fintype.bijective_iff_injective_and_card _).2
    ⟨inj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ bij (fun p => f (extend i p.1 p.2)) f fun _ => rfl).symm

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma dist'_shuffle (y : Fin (n + 1) → F) (i l : Fin (n + 1)) (π : Perm (Fin n)) :
    dist' (y ∘ extend i l π) i = dist' y l ∘ π := by
  funext j
  simp [dist', extend_self, extend_succAbove]

lemma mX_pos {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a b : Fin n → ℝ) : 1 ≤ mX k a b := by
  obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint a b)
  have hmem : p ∈ nbrs k a b := by simp [nbrs, hp]
  refine card_pos.2 ⟨p, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  unfold maxOn
  split_ifs with h
  exacts [le_sup' a hmem, absurd ⟨p, hmem⟩ h]

lemma mY_pos {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a b : Fin n → ℝ) : 1 ≤ mY k a b := by
  rw [← mX_swap]; exact mX_pos hk hkn b a

/-- If every centre's contribution averages to `c` over all shuffles, the estimator
`c - N⁻¹ ∑ᵢ (contribution of i)` averages to zero. -/
lemma sum_shuffles_eq_zero (c : ℝ) (g : Perm (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (h : ∀ i l, ∑ π : Perm (Fin n), g (extend i l π) i = n.factorial * c) :
    ∑ σ, (c - ((n : ℝ) + 1)⁻¹ * ∑ i, g σ i) = 0 := by
  have hi : ∀ i, ∑ σ, g σ i = (n + 1).factorial * c := by
    intro i
    rw [sum_perm_eq i, sum_congr rfl fun l _ => h i l, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.factorial_succ]
    push_cast; ring
  rw [sum_sub_distrib, ← mul_sum, sum_comm, sum_congr rfl fun i _ => hi i, sum_const, sum_const,
    card_univ, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Corollary 2, first estimator.** For any fixed `x`, `y` with no cross-centre ties, the sum over
all `N!` ways of pairing the x's with the y's is exactly zero. -/
theorem corollary2_first {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) (h : NoTiesCross x y) :
    ∑ σ : Perm (Fin (n + 1)), ksg1 k x (y ∘ σ) = 0 := by
  unfold ksg1
  refine sum_shuffles_eq_zero _ _ fun i l => ?_
  simp_rw [dist'_shuffle, psi_succ]
  have hs := sum_matchings_first hk hkn (h i l)
  have : ∀ π : Perm (Fin n),
      (H (nX k (dist' x i) (dist' y l ∘ π)) - Real.eulerMascheroniConstant)
        + (H (nY k (dist' x i) (dist' y l ∘ π)) - Real.eulerMascheroniConstant)
      = (H (nX k (dist' x i) (dist' y l ∘ π)) + H (nY k (dist' x i) (dist' y l ∘ π)))
        - 2 * Real.eulerMascheroniConstant := fun π => by ring
  rw [sum_congr rfl fun π _ => this π, sum_sub_distrib, hs, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, psi_pos hk]
  ring

/-- **Corollary 2, second estimator.** -/
theorem corollary2_second {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) (h : NoTiesCross x y) :
    ∑ σ : Perm (Fin (n + 1)), ksg2 k x (y ∘ σ) = 0 := by
  unfold ksg2
  refine sum_shuffles_eq_zero _ _ fun i l => ?_
  simp_rw [dist'_shuffle]
  have hs := sum_matchings_second hk hkn (h i l)
  have : ∀ π : Perm (Fin n),
      psi (mX k (dist' x i) (dist' y l ∘ π)) + psi (mY k (dist' x i) (dist' y l ∘ π))
      = (H (mX k (dist' x i) (dist' y l ∘ π) - 1) + H (mY k (dist' x i) (dist' y l ∘ π) - 1))
        - 2 * Real.eulerMascheroniConstant := by
    intro π
    rw [psi_pos (mX_pos hk hkn _ _), psi_pos (mY_pos hk hkn _ _)]
    ring
  rw [sum_congr rfl fun π _ => this π, sum_sub_distrib, hs, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, psi_pos hk, psi_succ]
  ring

end SB10
