/- Lemma 2.5: existence and uniqueness of the factorisation, and the recursion for U⁻¹. -/
import XiZeros.Defs

namespace XiZeros
open Matrix Finset

/-- Row `i` of `U⁻¹` (block counts, 1-based): the left eigenvector with `v i i = 1`. -/
noncomputable def v (q : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = i then 1
  else if _h : j < i then
    -(∑ k ∈ (Ioc j i).attach, v q i k.1 * q k.1 j) / (lam q i - lam q j)
  else 0
termination_by i - j
decreasing_by
  have := k.2
  rw [mem_Ioc] at this
  omega

/-- `a i`: the first column of `U⁻¹`. -/
noncomputable def a (q : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := v q i 1

variable (q : ℕ → ℕ → ℝ)

lemma v_self (i : ℕ) : v q i i = 1 := by rw [v]; simp

lemma v_lt {i j : ℕ} (h : j < i) :
    v q i j = -(∑ k ∈ Ioc j i, v q i k * q k j) / (lam q i - lam q j) := by
  rw [v, if_neg h.ne, dif_pos h, sum_attach (Ioc j i) (fun k => v q i k * q k j)]

/-- Standing hypotheses on the rates. -/
structure Good (q : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ k, 1 ≤ k → q k 0 = 0
  inc : ∀ k, 1 ≤ k → lam q k < lam q (k + 1)

variable {q}

lemma Good.mono (g : Good q) {i j : ℕ} (hj : 1 ≤ j) (h : j < i) : lam q j < lam q i := by
  induction i, (Nat.succ_le_of_lt h) using Nat.le_induction with
  | base => exact g.inc j hj
  | succ n hn ih => exact (ih (by omega)).trans (g.inc n (by omega))

lemma Good.ne (g : Good q) {i j : ℕ} (hj : 1 ≤ j) (h : j < i) : lam q i - lam q j ≠ 0 :=
  sub_ne_zero.2 (g.mono hj h).ne'

/-- The defining equation `(v Q)_j = -λ_i v_j` for `j < i`, cleared of denominators. -/
lemma Good.eqn (g : Good q) {i j : ℕ} (hj : 1 ≤ j) (h : j < i) :
    (lam q i - lam q j) * v q i j = -(∑ k ∈ Ioc j i, v q i k * q k j) := by
  rw [v_lt q h, mul_div_cancel₀ _ (g.ne hj h)]

/-- `Q` as a function on 1-based block counts, diagonal included. -/
noncomputable def Qf (q : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  if j < k then q k j else if k = j then -lam q k else 0

lemma Qmat_apply (n : ℕ) (i j : Fin n) : Qmat q n i j = Qf q (i.val + 1) (j.val + 1) := by
  unfold Qmat Qf
  congr 1
  · exact propext (show j.val < i.val ↔ j.val + 1 < i.val + 1 by omega)
  · congr 1
    exact propext (show i = j ↔ i.val + 1 = j.val + 1 by rw [Fin.ext_iff]; omega)

/-- `v Q = -λ_i v`, summing over all columns. -/
lemma Good.left_eigen (g : Good q) {n i j : ℕ} (hi : i ≤ n) (hj : 1 ≤ j) (hji : j ≤ i) :
    ∑ k ∈ Icc 1 n, (if k ≤ i then v q i k else 0) * Qf q k j = -lam q i * v q i j := by
  have h1 : ∑ k ∈ Icc 1 n, (if k ≤ i then v q i k else 0) * Qf q k j
      = ∑ k ∈ Icc j i, v q i k * Qf q k j := by
    symm
    apply sum_subset_zero_on_sdiff
    · intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [mem_sdiff, mem_Icc] at hk
      by_cases hki : k ≤ i
      · have : Qf q k j = 0 := by
          unfold Qf
          rw [if_neg (by omega), if_neg (by omega)]
        simp [this]
      · simp [hki]
    · intro k hk
      simp only [mem_Icc] at hk
      simp [hk.2]
  rw [h1, ← Ioc_insert_left hji, sum_insert (by simp)]
  have h2 : ∑ k ∈ Ioc j i, v q i k * Qf q k j = ∑ k ∈ Ioc j i, v q i k * q k j := by
    apply sum_congr rfl
    intro k hk
    rw [mem_Ioc] at hk
    simp [Qf, hk.1]
  have h3 : Qf q j j = -lam q j := by simp [Qf]
  rw [h2, h3]
  rcases eq_or_lt_of_le hji with rfl | h
  · simp [v_self, mul_comm]
  · have := g.eqn hj h
    linear_combination this

/-- The matrix of rows `v`. -/
noncomputable def Vmat (q : ℕ → ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if j ≤ i then v q (i.val + 1) (j.val + 1) else 0

lemma Vmat_diag (n : ℕ) (i : Fin n) : Vmat q n i i = 1 := by simp [Vmat, v_self]

lemma Vmat_low (n : ℕ) : (Vmat q n).BlockTriangular OrderDual.toDual := by
  intro i j h
  have h' : i < j := h
  simp [Vmat, not_le.2 h']

lemma sum_fin_Icc (n : ℕ) (f : ℕ → ℝ) : ∑ k : Fin n, f (k.val + 1) = ∑ k ∈ Icc 1 n, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) n]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_Icc_succ_top (by omega), ih]

lemma Good.Vmat_mul_Qmat (g : Good q) (n : ℕ) :
    Vmat q n * Qmat q n = diagonal (fun i => Qmat q n i i) * Vmat q n := by
  ext i j
  rw [diagonal_mul, mul_apply]
  have hd : Qmat q n i i = -lam q (i.val + 1) := by simp [Qmat]
  have hs : ∑ k : Fin n, Vmat q n i k * Qmat q n k j
      = ∑ k ∈ Icc 1 n, (if k ≤ i.val + 1 then v q (i.val + 1) k else 0) * Qf q k (j.val + 1) := by
    rw [← sum_fin_Icc n (fun k => (if k ≤ i.val + 1 then v q (i.val + 1) k else 0)
      * Qf q k (j.val + 1))]
    apply sum_congr rfl
    intro k _
    rw [Qmat_apply]
    have : k ≤ i ↔ k.val + 1 ≤ i.val + 1 := show k.val ≤ i.val ↔ _ by omega
    simp only [Vmat, this]
  rw [hs, hd]
  by_cases hji : j ≤ i
  · rw [g.left_eigen (i := i.val + 1) (by omega) (by omega) ((by have : j.val ≤ i.val := hji; omega))]
    simp [Vmat, hji]
  · have h0 : Vmat q n i j = 0 := by simp [Vmat, hji]
    rw [h0, mul_zero]
    apply sum_eq_zero
    intro k _
    split_ifs with hk
    · have : Qf q k (j.val + 1) = 0 := by
        unfold Qf
        have : i.val < j.val := not_le.1 hji
        rw [if_neg (by omega), if_neg (by omega)]
      simp [this]
    · simp

lemma det_low {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.BlockTriangular OrderDual.toDual)
    (hd : ∀ i, M i i = 1) : M.det = 1 := by
  rw [det_of_lowerTriangular M h]
  simp [hd]

lemma Vmat_det (n : ℕ) : (Vmat q n).det = 1 := det_low _ (Vmat_low n) (Vmat_diag n)

/-- Lemma 2.5, existence. -/
theorem Good.exists_factor (g : Good q) (n : ℕ) : ∃ U, IsFactor q n U := by
  have hu : IsUnit (Vmat q n).det := by rw [Vmat_det]; exact isUnit_one
  haveI : Invertible (Vmat q n) := (Vmat q n).invertibleOfIsUnitDet hu
  have hlow : (Vmat q n)⁻¹.BlockTriangular OrderDual.toDual :=
    blockTriangular_inv_of_blockTriangular (Vmat_low n)
  have hlow' : ∀ i j : Fin n, i < j → (Vmat q n)⁻¹ i j = 0 := fun i j h => hlow h
  refine ⟨(Vmat q n)⁻¹, ?_, hlow', ?_⟩
  · intro i
    have h1 : (Vmat q n * (Vmat q n)⁻¹) i i = 1 := by
      rw [mul_nonsing_inv _ hu, one_apply_eq]
    rw [mul_apply, sum_eq_single i] at h1
    · rwa [Vmat_diag, one_mul] at h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hlow' k i h, mul_zero]
      · have : Vmat q n i k = 0 := Vmat_low n h
        rw [this, zero_mul]
    · simp
  · rw [nonsing_inv_nonsing_inv _ hu, Matrix.mul_assoc, ← g.Vmat_mul_Qmat n, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Lemma 2.5, uniqueness: any factorisation has `U⁻¹` equal to the matrix of rows `v`. -/
theorem Good.factor_inv (g : Good q) {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (h : IsFactor q n U) :
    U⁻¹ = Vmat q n := by
  have hUl : U.BlockTriangular OrderDual.toDual := fun i j hij => h.lower i j hij
  have hu : IsUnit U.det := by rw [det_low U hUl h.unit_diag]; exact isUnit_one
  haveI : Invertible U := U.invertibleOfIsUnitDet hu
  set W := U⁻¹ with hW
  have hWl : W.BlockTriangular OrderDual.toDual := blockTriangular_inv_of_blockTriangular hUl
  have hWl' : ∀ i j : Fin n, i < j → W i j = 0 := fun i j h => hWl h
  have hWd : ∀ i, W i i = 1 := by
    intro i
    have h1 : (U * W) i i = 1 := by rw [hW, mul_nonsing_inv _ hu, one_apply_eq]
    rw [mul_apply, sum_eq_single i] at h1
    · rwa [h.unit_diag, one_mul] at h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hh | hh
      · rw [hWl' k i hh, mul_zero]
      · rw [h.lower i k hh, zero_mul]
    · simp
  have hWQ : W * Qmat q n = diagonal (fun i => Qmat q n i i) * W := by
    conv_lhs => rw [h.factor]
    rw [← hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, nonsing_inv_mul _ hu, Matrix.one_mul]
  have key : ∀ i j : Fin n, j ≤ i → W i j = v q (i.val + 1) (j.val + 1) := by
    intro i
    suffices ∀ d (j : Fin n), j ≤ i → i.val - j.val = d → W i j = v q (i.val + 1) (j.val + 1) from
      fun j hj => this _ j hj rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj hd
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [hWd, v_self]
      have hlt' : j.val < i.val := hlt
      have e1 := congrFun (congrFun hWQ i) j
      have e2 := congrFun (congrFun (g.Vmat_mul_Qmat n) i) j
      rw [diagonal_mul, mul_apply] at e1 e2
      have hsum : ∑ k, W i k * Qmat q n k j - ∑ k, Vmat q n i k * Qmat q n k j
          = (W i j - Vmat q n i j) * Qmat q n j j := by
        rw [← sum_sub_distrib, sum_eq_single j]
        · ring
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with hh | hh
          · have : Qmat q n k j = 0 := by
              simp [Qmat, not_lt.2 hh.le, hh.ne]
            simp [this]
          · have : W i k = Vmat q n i k := by
              by_cases hki : k ≤ i
              · rw [ih (i.val - k.val) (by
                  have : j.val < k.val := hh
                  have : k.val ≤ i.val := hki
                  omega) k hki rfl]
                simp [Vmat, hki]
              · rw [hWl' i k (not_le.1 hki)]
                simp [Vmat, hki]
            simp [this]
        · simp
      have hV : Vmat q n i j = v q (i.val + 1) (j.val + 1) := by simp [Vmat, hj]
      have hjj : Qmat q n j j = -lam q (j.val + 1) := by simp [Qmat]
      have hii : Qmat q n i i = -lam q (i.val + 1) := by simp [Qmat]
      rw [e1, e2, hjj, hii] at hsum
      have hne := g.ne (i := i.val + 1) (j := j.val + 1) (by omega) (by omega)
      have : (W i j - Vmat q n i j) * (lam q (i.val + 1) - lam q (j.val + 1)) = 0 := by
        linear_combination -hsum
      rw [← hV]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  ext i j
  by_cases hj : j ≤ i
  · rw [key i j hj]; simp [Vmat, hj]
  · rw [hWl' i j (not_le.1 hj)]; simp [Vmat, hj]

/-- The zero count of the first column of `U⁻¹` in terms of `a`. -/
theorem Good.zeroCount_eq (g : Good q) {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsFactor q n U) [DecidablePred fun i => a q i = 0] :
    zeroCount U = ((Icc 1 n).filter (fun i => a q i = 0)).card := by
  classical
  have hc : ∀ i : Fin n, (∀ j : Fin n, j.val = 0 → U⁻¹ i j = 0) ↔ a q (i.val + 1) = 0 := by
    intro i
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have h0 : (⟨0, hn⟩ : Fin n) ≤ i := Nat.zero_le _
    rw [g.factor_inv h]
    constructor
    · intro hz
      simpa [Vmat, h0, a] using hz ⟨0, hn⟩ rfl
    · intro hz j hj
      have : j = ⟨0, hn⟩ := Fin.ext hj
      subst this
      simpa [Vmat, h0, a] using hz
  unfold zeroCount
  refine card_bij (fun i _ => i.val + 1) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, i.isLt⟩, (hc i).1 hi⟩
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    refine ⟨⟨k - 1, by omega⟩, ?_, hk1⟩
    simp only [mem_filter, mem_univ, true_and]
    apply (hc _).2
    simpa [hk1] using hk.2

/-- Row sums of `U⁻¹` vanish. -/
theorem Good.row_sum (g : Good q) {i : ℕ} (hi : 2 ≤ i) : ∑ j ∈ Icc 1 i, v q i j = 0 := by
  have hQ : ∀ k ∈ Icc 1 i, ∑ j ∈ Icc 1 i, Qf q k j = 0 := by
    intro k hk
    rw [mem_Icc] at hk
    have h1 : ∑ j ∈ Icc 1 i, Qf q k j = ∑ j ∈ range (k + 1), Qf q k j := by
      have e : ∑ j ∈ Icc 1 i, Qf q k j = ∑ j ∈ Icc 1 k, Qf q k j := by
        symm
        apply sum_subset (Icc_subset_Icc_right hk.2)
        intro j hj hj'
        simp only [mem_Icc] at hj hj'
        unfold Qf
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
      have : Qf q k 0 = 0 := by
        simp [Qf, show 0 < k by omega, g.zero k hk.1]
      rw [this, zero_add]
      rfl
    rw [h1, sum_range_succ]
    have : ∑ j ∈ range k, Qf q k j = lam q k := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp [Qf, hj]
    rw [this]
    simp [Qf]
  have h2 : ∑ j ∈ Icc 1 i, -lam q i * v q i j = 0 := by
    have : ∀ j ∈ Icc 1 i, -lam q i * v q i j = ∑ k ∈ Icc 1 i, v q i k * Qf q k j := by
      intro j hj
      rw [mem_Icc] at hj
      rw [← g.left_eigen (n := i) le_rfl hj.1 hj.2]
      apply sum_congr rfl
      intro k hk
      rw [mem_Icc] at hk
      simp [hk.2]
    rw [sum_congr rfl this, sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [← mul_sum, hQ k hk, mul_zero]
  rw [← mul_sum] at h2
  have hpos : 0 < lam q i := by
    have : lam q 1 = 0 := by simp [lam, g.zero 1 le_rfl]
    rw [← this]
    exact g.mono le_rfl hi
  exact (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hpos.ne')

end XiZeros
