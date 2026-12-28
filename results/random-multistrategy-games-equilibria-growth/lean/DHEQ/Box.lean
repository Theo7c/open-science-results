import Mathlib

/-! Step 3: volume of `{y : 0 ≤ y_i ≤ b_i, 0 ≤ m - ∑ y ≤ b_n}` is at most `∏_{j ≠ l} b_j`
for every `l`. -/

open MeasureTheory Matrix

namespace DHEQ

variable {N : ℕ}

theorem box_last (s : Set (Fin N → ℝ)) (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ y ∈ s, ∀ i, 0 ≤ y i ∧ y i ≤ b i) : volume s ≤ ENNReal.ofReal (∏ i, b i) := by
  have h : s ⊆ Set.pi Set.univ fun i => Set.Icc 0 (b i) := fun y hy i _ => hs y hy i
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => hb i]
  simp

theorem box_repl (s : Set (Fin N → ℝ)) (b : Fin N → ℝ) (b0 m : ℝ) (hb : ∀ i, 0 ≤ b i)
    (h0 : 0 ≤ b0) (hs : ∀ y ∈ s, ∀ i, 0 ≤ y i ∧ y i ≤ b i)
    (hs0 : ∀ y ∈ s, 0 ≤ m - ∑ i, y i ∧ m - ∑ i, y i ≤ b0) (l : Fin N) :
    volume s ≤ ENNReal.ofReal (∏ i, Function.update b l b0 i) := by
  let M : Matrix (Fin N) (Fin N) ℝ := updateRow 1 l fun _ => -1
  have hM : M.det = -1 := by
    simp only [M]
    rw [← det_transpose, ← updateCol_transpose, transpose_one, ← cramer_apply, cramer_one]; rfl
  have hv : volume (M.mulVecLin '' s) = volume s := by
    rw [Measure.addHaar_image_linearMap, ← toLin'_apply', LinearMap.det_toLin', hM]; simp
  have hMl : ∀ y, (M *ᵥ y) l = -∑ i, y i := fun y => by
    simp [M, mulVec, dotProduct]
  have hMi : ∀ y i, i ≠ l → (M *ᵥ y) i = y i := fun y i hi => by
    simp [M, mulVec, dotProduct, updateRow_ne hi, one_apply]
  have h : M.mulVecLin '' s ⊆ Set.pi Set.univ
      fun i => Set.Icc (if i = l then -m else 0) (if i = l then -m + b0 else b i) := by
    rintro _ ⟨y, hy, rfl⟩ i _
    rw [mulVecLin_apply]
    by_cases hi : i = l
    · subst hi
      simp only [↓reduceIte, hMl, Set.mem_Icc]
      constructor <;> linarith [(hs0 y hy).1, (hs0 y hy).2]
    · simp only [hi, ↓reduceIte, hMi y i hi]; exact hs y hy i
  rw [← hv]
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => by
    by_cases hi : i = l
    · subst hi; simpa using h0
    · simpa [hi] using hb i]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = l
  · subst hi; simp
  · simp [hi]

/-- With `n = N + 1` bounds `B x_j`, `∑ x_j = 1`: volume at most `n B^N ∏ x_j`. -/
theorem box (s : Set (Fin N → ℝ)) (x : Fin (N + 1) → ℝ) (B m : ℝ) (hx : ∀ i, 0 < x i)
    (hB : 0 ≤ B) (h1 : ∑ j, x j = 1)
    (hs : ∀ y ∈ s, ∀ i : Fin N, 0 ≤ y i ∧ y i ≤ B * x i.castSucc)
    (hs0 : ∀ y ∈ s, 0 ≤ m - ∑ i, y i ∧ m - ∑ i, y i ≤ B * x (Fin.last N)) :
    volume s ≤ ENNReal.ofReal (((N : ℝ) + 1) * B ^ N * ∏ j, x j) := by
  obtain ⟨l, hl⟩ : ∃ l, 1 ≤ ((N : ℝ) + 1) * x l := by
    by_contra hn
    push Not at hn
    have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (N + 1))))
      Finset.univ_nonempty fun j _ => hn j
    rw [← Finset.mul_sum, h1] at this
    simp at this
  have hP : ∀ j : Fin N, 0 ≤ B * x j.castSucc := fun j => mul_nonneg hB (hx _).le
  have key : ∀ P : ℝ, 0 ≤ P → B ^ N * P ≤ ((N : ℝ) + 1) * B ^ N * (x l * P) := fun P hP => by
    have : 0 ≤ B ^ N * P := by positivity
    nlinarith
  revert hl key
  refine Fin.lastCases (fun hl key => ?_) (fun l hl key => ?_) l
  · refine (box_last s _ hP hs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc x, mul_comm _ (x (Fin.last N))]
    simpa using key _ (Finset.prod_nonneg fun i _ => (hx i.castSucc).le)
  · refine (box_repl s _ (B * x (Fin.last N)) m hP (mul_nonneg hB (hx _).le) hs hs0 l).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h2 : Function.update (fun i : Fin N => B * x i.castSucc) l (B * x (Fin.last N)) =
        fun i => B * Function.update (fun i : Fin N => x i.castSucc) l (x (Fin.last N)) i := by
      funext i; by_cases h : i = l
      · subst h; simp
      · simp [h]
    have h3 := Finset.mul_prod_erase Finset.univ (fun i : Fin N => x i.castSucc) (Finset.mem_univ l)
    have h4 : ∏ i, Function.update (fun i : Fin N => x i.castSucc) l (x (Fin.last N)) i =
        x (Fin.last N) * ∏ i ∈ Finset.univ.erase l, x i.castSucc := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ l), Finset.sdiff_singleton_eq_erase]
    rw [h2, Finset.prod_mul_distrib, h4, Fin.prod_univ_castSucc x, ← h3]
    have h5 := key (x (Fin.last N) * ∏ i ∈ Finset.univ.erase l, x i.castSucc)
      (mul_nonneg (hx _).le (Finset.prod_nonneg fun i _ => (hx _).le))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact h5.trans (le_of_eq (by ring))

end DHEQ
