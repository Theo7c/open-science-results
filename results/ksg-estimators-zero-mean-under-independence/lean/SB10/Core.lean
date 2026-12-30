import SB10.Defs

/-!
# Combinatorial core: averages over all matchings of two lists of distances
-/

namespace SB10

open Finset Equiv

variable {n : ℕ}

/-! ## Order statistics -/

lemma lt_card_filter_iff {f : Fin n → ℝ} (hf : StrictMono f) (p : ℝ → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≤ y → p y → p x) (i : Fin n) :
    i.val < #{j | p (f j)} ↔ p (f i) := by
  constructor
  · intro h
    by_contra hc
    have : ({j | p (f j)} : Finset (Fin n)) ⊆ Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [mem_Iio]
      by_contra hij
      exact hc (hp _ _ (hf.monotone (not_lt.1 hij)) hj)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : Iic i ⊆ ({j | p (f j)} : Finset (Fin n)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and]
      exact hp _ _ (hf.monotone (mem_Iic.1 hj)) h
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

lemma card_filter_comp (s : Perm (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    #{j | p (s j)} = #{j | p j} :=
  card_equiv s (by simp)

lemma kth_le_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) (x : ℝ) :
    kth k d ≤ x ↔ k ≤ #{j | d j ≤ x} := by
  have h : k - 1 < n := by omega
  rw [kth, dite_eq_left h, ← card_filter_comp (Tuple.sort d) (fun j => d j ≤ x)]
  have hm : Monotone (d ∘ Tuple.sort d) := Tuple.monotone_sort d
  constructor
  · intro hx
    have : Iic (⟨k - 1, h⟩ : Fin n) ⊆ ({j | d (Tuple.sort d j) ≤ x} : Finset (Fin n)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and]
      exact le_trans (hm (mem_Iic.1 hj)) hx
    have := card_le_card this
    rw [Fin.card_Iic] at this
    simp only at this
    omega
  · intro hc
    by_contra hx
    have : ({j | d (Tuple.sort d j) ≤ x} : Finset (Fin n)) ⊆ Iio ⟨k - 1, h⟩ := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [mem_Iio]
      by_contra hij
      exact hx (le_trans (hm (not_lt.1 hij)) hj)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    simp only at this
    omega

lemma lt_kth_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) (x : ℝ) :
    x < kth k d ↔ #{j | d j ≤ x} < k := by
  rw [← not_le, kth_le_iff hk hkn, not_le]

lemma exists_eq_kth {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) :
    ∃ p, d p = kth k d := by
  have h : k - 1 < n := by omega
  exact ⟨_, by rw [kth, dite_eq_left h]⟩

/-- With no ties, exactly `k - 1` numbers are below the `k`-th smallest. -/
lemma eq_kth_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {d : Fin n → ℝ} (hd : Function.Injective d)
    (p : Fin n) : d p = kth k d ↔ #{j | d j < d p} = k - 1 := by
  have key : ∀ q, #{j | d j ≤ d q} = #{j | d j < d q} + 1 := by
    intro q
    have : ({j | d j ≤ d q} : Finset (Fin n)) = insert q ({j | d j < d q} : Finset (Fin n)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, hd.eq_iff]
      tauto
    rw [this, card_insert_of_notMem (by simp)]
  have main : ∀ q, d q = kth k d → #{j | d j < d q} = k - 1 := by
    intro q hq
    have h1 : k ≤ #{j | d j ≤ d q} := (kth_le_iff hk hkn d _).1 hq.ge
    have h2 : ¬ k ≤ #{j | d j < d q} := by
      intro h
      have hne : ({j | d j < d q} : Finset (Fin n)).Nonempty := card_pos.1 (by omega)
      obtain ⟨r, hr, hmax⟩ := exists_max_image _ d hne
      have : kth k d ≤ d r := by
        rw [kth_le_iff hk hkn]
        refine le_trans h (card_le_card fun j hj => ?_)
        simp only [mem_filter, mem_univ, true_and]
        exact hmax j hj
      simp only [mem_filter, mem_univ, true_and] at hr
      linarith
    have := key q
    omega
  refine ⟨main p, fun h => ?_⟩
  obtain ⟨q, hq⟩ := exists_eq_kth hk hkn d
  have hq' := main q hq
  rcases lt_trichotomy (d p) (d q) with hlt | heq | hlt
  · have : #{j | d j ≤ d p} ≤ #{j | d j < d q} := card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hlt
    have := key p
    omega
  · rw [heq, hq]
  · have : #{j | d j ≤ d q} ≤ #{j | d j < d p} := card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hlt
    have := key q
    omega

/-! ## Relabelling the points changes nothing -/

lemma joint_comp (a b : Fin n → ℝ) (s : Perm (Fin n)) : joint (a ∘ s) (b ∘ s) = joint a b ∘ s := rfl

lemma kth_comp {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) (s : Perm (Fin n)) :
    kth k (d ∘ s) = kth k d := by
  have : ∀ x, kth k (d ∘ s) ≤ x ↔ kth k d ≤ x := by
    intro x
    rw [kth_le_iff hk hkn, kth_le_iff hk hkn]
    simp only [Function.comp_apply]
    rw [card_filter_comp s (fun j => d j ≤ x)]
  exact le_antisymm ((this _).2 le_rfl) ((this _).1 le_rfl)

section
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a b : Fin n → ℝ) (s : Perm (Fin n))
include hk hkn

lemma nX_comp : nX k (a ∘ s) (b ∘ s) = nX k a b := by
  unfold nX
  rw [joint_comp, kth_comp hk hkn]
  exact card_filter_comp s (fun j => a j < kth k (joint a b))

lemma nY_comp : nY k (a ∘ s) (b ∘ s) = nY k a b := by
  unfold nY
  rw [joint_comp, kth_comp hk hkn]
  exact card_filter_comp s (fun j => b j < kth k (joint a b))

lemma mem_nbrs_comp (j : Fin n) : j ∈ nbrs k (a ∘ s) (b ∘ s) ↔ s j ∈ nbrs k a b := by
  simp only [nbrs, mem_filter, mem_univ, true_and]
  rw [joint_comp, kth_comp hk hkn]
  rfl

lemma maxOn_comp (f : Fin n → ℝ) :
    maxOn (nbrs k (a ∘ s) (b ∘ s)) (f ∘ s) = maxOn (nbrs k a b) f := by
  have himg : (nbrs k (a ∘ s) (b ∘ s)).image s = nbrs k a b := by
    ext j
    simp only [mem_image, mem_nbrs_comp hk hkn]
    exact ⟨fun ⟨r, hr, e⟩ => e ▸ hr, fun h => ⟨s.symm j, by simpa using h, by simp⟩⟩
  rw [← himg]
  unfold maxOn
  by_cases h : (nbrs k (a ∘ s) (b ∘ s)).Nonempty
  · rw [dite_eq_left h, dite_eq_left (h.image _), sup'_image]
  · rw [dite_eq_right h, dite_eq_right (by simpa using h)]

lemma mX_comp : mX k (a ∘ s) (b ∘ s) = mX k a b := by
  unfold mX
  rw [maxOn_comp hk hkn]
  exact card_filter_comp s (fun j => a j ≤ maxOn (nbrs k a b) a)

lemma mY_comp : mY k (a ∘ s) (b ∘ s) = mY k a b := by
  unfold mY
  rw [maxOn_comp hk hkn]
  exact card_filter_comp s (fun j => b j ≤ maxOn (nbrs k a b) b)

end

lemma joint_swap (a b : Fin n → ℝ) : joint b a = joint a b := funext fun _ => max_comm _ _

lemma nbrs_swap (k : ℕ) (a b : Fin n → ℝ) : nbrs k b a = nbrs k a b := by
  unfold nbrs; rw [joint_swap]

lemma nX_swap (k : ℕ) (a b : Fin n → ℝ) : nX k b a = nY k a b := by
  unfold nX nY; rw [joint_swap]

lemma nY_swap (k : ℕ) (a b : Fin n → ℝ) : nY k b a = nX k a b := by
  unfold nX nY; rw [joint_swap]

lemma mX_swap (k : ℕ) (a b : Fin n → ℝ) : mX k b a = mY k a b := by
  unfold mX mY; rw [nbrs_swap]

lemma mY_swap (k : ℕ) (a b : Fin n → ℝ) : mY k b a = mX k a b := by
  unfold mX mY; rw [nbrs_swap]

/-! ## Counting matchings -/

/-- Number of ranks `r < i` that the matching sends below `j`. -/
def M (π : Perm (Fin n)) (i j : ℕ) : ℕ := #{r : Fin n | r.val < i ∧ (π r).val < j}

/-- Number of matchings with `M π i j ≤ k - 1`. -/
def Q (k i j : ℕ) : ℝ := #{π : Perm (Fin n) | M π i j < k}

lemma M_succ_left (π : Perm (Fin n)) {i : ℕ} (hi : i < n) (j : ℕ) :
    M π (i + 1) j = M π i j + if (π ⟨i, hi⟩).val < j then 1 else 0 := by
  unfold M
  split_ifs with h
  · have : ({r : Fin n | r.val < i + 1 ∧ (π r).val < j} : Finset (Fin n))
        = insert ⟨i, hi⟩ ({r : Fin n | r.val < i ∧ (π r).val < j} : Finset (Fin n)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Fin.ext h1)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨by omega, h2⟩
    rw [this, card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
      · exact ⟨h1, h2⟩
      · have : r = ⟨i, hi⟩ := Fin.ext h1
        exact absurd (this ▸ h2) h
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma M_inv (π : Perm (Fin n)) (i j : ℕ) : M π⁻¹ j i = M π i j := by
  unfold M
  refine card_equiv π⁻¹ fun r => ?_
  simp [and_comm]

lemma M_succ_right (π : Perm (Fin n)) (i : ℕ) {j : ℕ} (hj : j < n) :
    M π i (j + 1) = M π i j + if (π⁻¹ ⟨j, hj⟩).val < i then 1 else 0 := by
  rw [← M_inv π i (j + 1), M_succ_left π⁻¹ hj, M_inv]

/-- Matchings that send rank `i` to `j` with exactly `k - 1` earlier ranks below `j`. -/
def R (k i j : ℕ) (hi : i < n) (hj : j < n) : ℕ :=
  #{π : Perm (Fin n) | π ⟨i, hi⟩ = ⟨j, hj⟩ ∧ M π i j = k - 1}

lemma card_filter_sub {α : Type*} [Fintype α] (p q r : α → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] (h : ∀ x, p x ↔ q x ∨ r x) (hqr : ∀ x, q x → ¬ r x) :
    (#{x | p x} : ℝ) - #{x | q x} = #{x | r x} := by
  classical
  have : ({x | p x} : Finset α) = ({x | q x} : Finset α) ∪ ({x | r x} : Finset α) := by
    ext x; simp [h]
  rw [this, card_union_of_disjoint]
  · push_cast; ring
  · rw [disjoint_filter]; exact fun x _ => hqr x

lemma square_left {k i j : ℕ} (hk : 1 ≤ k) (hi : i < n) (hj : j < n) :
    Q (n := n) k i (j + 1) - Q (n := n) k (i + 1) (j + 1) = ((j : ℝ) + 1) * R k i j hi hj := by
  have h1 : Q (n := n) k i (j + 1) - Q (n := n) k (i + 1) (j + 1)
      = #{π : Perm (Fin n) | (π ⟨i, hi⟩).val < j + 1 ∧ M π i (j + 1) = k - 1} := by
    unfold Q
    refine card_filter_sub _ _ _ (fun π => ?_) (fun π => ?_)
    · rw [M_succ_left π hi]; split_ifs <;> omega
    · rw [M_succ_left π hi]; split_ifs <;> omega
  have h2 : #{π : Perm (Fin n) | (π ⟨i, hi⟩).val < j + 1 ∧ M π i (j + 1) = k - 1}
      = (j + 1) * R k i j hi hj := by
    rw [card_eq_sum_card_fiberwise (f := fun π : Perm (Fin n) => π ⟨i, hi⟩)
      (t := Iic (⟨j, hj⟩ : Fin n))]
    · have : ∀ l ∈ Iic (⟨j, hj⟩ : Fin n),
          #{π ∈ ({π : Perm (Fin n) | (π ⟨i, hi⟩).val < j + 1 ∧ M π i (j + 1) = k - 1} :
            Finset _) | π ⟨i, hi⟩ = l} = R k i j hi hj := by
        intro l hl
        rw [mem_Iic] at hl
        have hlj : l.val ≤ j := hl
        rw [filter_filter]
        unfold R
        refine card_equiv (Equiv.mulLeft (swap l ⟨j, hj⟩)) fun π => ?_
        simp only [mem_filter, mem_univ, true_and, coe_mulLeft, Perm.mul_apply]
        have hM : π ⟨i, hi⟩ = l → M (swap l ⟨j, hj⟩ * π) i j = M π i (j + 1) := by
          intro hπ
          unfold M
          congr 1
          refine filter_congr fun r _ => and_congr_right fun hr => ?_
          have hne : π r ≠ l := by
            rw [← hπ]
            intro h
            have := congrArg Fin.val (π.injective h)
            simp only at this
            omega
          rw [Perm.mul_apply]
          by_cases hrj : π r = ⟨j, hj⟩
          · have h2 : l ≠ ⟨j, hj⟩ := fun h => hne (hrj.trans h.symm)
            have h3 : l.val ≠ j := fun h => h2 (Fin.ext h)
            rw [hrj, swap_apply_right]
            simp only
            omega
          · rw [swap_apply_of_ne_of_ne hne hrj]
            have : (π r).val ≠ j := fun h => hrj (Fin.ext h)
            omega
        have hsw : swap l ⟨j, hj⟩ (π ⟨i, hi⟩) = ⟨j, hj⟩ ↔ π ⟨i, hi⟩ = l := by
          rw [swap_apply_eq_iff, swap_apply_right]
        rw [hsw]
        constructor
        · rintro ⟨⟨_, h⟩, hπ⟩
          exact ⟨hπ, (hM hπ).trans h⟩
        · rintro ⟨hπ, h⟩
          exact ⟨⟨by rw [hπ]; omega, (hM hπ).symm.trans h⟩, hπ⟩
      rw [sum_congr rfl this, sum_const, Fin.card_Iic, smul_eq_mul]
    · intro π hπ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hπ
      rw [coe_Iic, Set.mem_Iic]
      exact Fin.le_def.2 (Nat.lt_succ_iff.1 hπ.1)
  rw [h1, h2]; push_cast; ring

lemma square_right {k i j : ℕ} (hk : 1 ≤ k) (hi : i < n) (hj : j < n) :
    Q (n := n) k (i + 1) j - Q (n := n) k (i + 1) (j + 1) = ((i : ℝ) + 1) * R k i j hi hj := by
  have h1 : Q (n := n) k (i + 1) j - Q (n := n) k (i + 1) (j + 1)
      = #{π : Perm (Fin n) | (π⁻¹ ⟨j, hj⟩).val < i + 1 ∧ M π (i + 1) j = k - 1} := by
    unfold Q
    refine card_filter_sub _ _ _ (fun π => ?_) (fun π => ?_)
    · rw [M_succ_right π (i + 1) hj]; split_ifs <;> omega
    · rw [M_succ_right π (i + 1) hj]; split_ifs <;> omega
  have h2 : #{π : Perm (Fin n) | (π⁻¹ ⟨j, hj⟩).val < i + 1 ∧ M π (i + 1) j = k - 1}
      = (i + 1) * R k i j hi hj := by
    rw [card_eq_sum_card_fiberwise (f := fun π : Perm (Fin n) => π⁻¹ ⟨j, hj⟩)
      (t := Iic (⟨i, hi⟩ : Fin n))]
    · have : ∀ l ∈ Iic (⟨i, hi⟩ : Fin n),
          #{π ∈ ({π : Perm (Fin n) | (π⁻¹ ⟨j, hj⟩).val < i + 1 ∧ M π (i + 1) j = k - 1} :
            Finset _) | π⁻¹ ⟨j, hj⟩ = l} = R k i j hi hj := by
        intro l hl
        rw [mem_Iic] at hl
        have hli : l.val ≤ i := hl
        rw [filter_filter]
        unfold R
        refine card_equiv (Equiv.mulRight (swap l ⟨i, hi⟩)) fun π => ?_
        simp only [mem_filter, mem_univ, true_and, coe_mulRight, Perm.mul_apply, swap_apply_right]
        have hinv : π⁻¹ ⟨j, hj⟩ = l ↔ π l = ⟨j, hj⟩ := by
          rw [Perm.inv_eq_iff_eq]; exact eq_comm
        have hM : π l = ⟨j, hj⟩ → M (π * swap l ⟨i, hi⟩) i j = M π (i + 1) j := by
          intro hπ
          unfold M
          refine card_equiv (swap l ⟨i, hi⟩) fun r => ?_
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [mem_univ, true_and, Perm.mul_apply]
          have key : (π (swap l ⟨i, hi⟩ r)).val < j → (r.val < i ↔ (swap l ⟨i, hi⟩ r).val < i + 1) := by
            intro hv
            by_cases hrl : r = l
            · subst hrl
              rw [swap_apply_left] at hv ⊢
              have hri : r ≠ ⟨i, hi⟩ := by
                rintro rfl
                rw [hπ] at hv
                exact lt_irrefl _ hv
              have : r.val ≠ i := fun h => hri (Fin.ext h)
              simp only
              omega
            by_cases hri : r = ⟨i, hi⟩
            · subst hri
              rw [swap_apply_right, hπ] at hv
              exact absurd hv (lt_irrefl _)
            rw [swap_apply_of_ne_of_ne hrl hri]
            have : r.val ≠ i := fun h => hri (Fin.ext h)
            omega
          exact ⟨fun h => ⟨(key h.2).1 h.1, h.2⟩, fun h => ⟨(key h.2).2 h.1, h.2⟩⟩
        rw [hinv]
        constructor
        · rintro ⟨⟨_, h⟩, hπ⟩
          exact ⟨hπ, (hM hπ).trans h⟩
        · rintro ⟨hπ, h⟩
          refine ⟨⟨?_, (hM hπ).symm.trans h⟩, hπ⟩
          rw [hinv.2 hπ]; omega
      rw [sum_congr rfl this, sum_const, Fin.card_Iic, smul_eq_mul]
    · intro π hπ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hπ
      rw [coe_Iic, Set.mem_Iic]
      exact Fin.le_def.2 (Nat.lt_succ_iff.1 hπ.1)
  rw [h1, h2]; push_cast; ring

/-- The potential whose increments are the path weights. -/
noncomputable def Phi (n k i j : ℕ) : ℝ :=
  (∑ r ∈ range i, Q (n := n) k (r + 1) 0 * ((r : ℝ) + 1)⁻¹) +
    ∑ m ∈ range j, Q (n := n) k i (m + 1) * ((m : ℝ) + 1)⁻¹

lemma Phi_right (k i j : ℕ) :
    Phi n k i (j + 1) - Phi n k i j = Q (n := n) k i (j + 1) * ((j : ℝ) + 1)⁻¹ := by
  unfold Phi; rw [sum_range_succ _ j]; ring

lemma Phi_down {k i j : ℕ} (hk : 1 ≤ k) (hi : i < n) (hj : j ≤ n) :
    Phi n k (i + 1) j - Phi n k i j = Q (n := n) k (i + 1) j * ((i : ℝ) + 1)⁻¹ := by
  induction j with
  | zero => unfold Phi; simp [sum_range_succ]
  | succ j ih =>
    have hjn : j < n := by omega
    have h1 := Phi_right (n := n) k (i + 1) j
    have h2 := Phi_right (n := n) k i j
    have h3 := ih (by omega)
    have l := square_left hk hi hjn
    have r := square_right hk hi hjn
    have key : Q (n := n) k (i + 1) j * ((i : ℝ) + 1)⁻¹ + Q (n := n) k (i + 1) (j + 1) * ((j : ℝ) + 1)⁻¹
        = Q (n := n) k (i + 1) (j + 1) * ((i : ℝ) + 1)⁻¹ + Q (n := n) k i (j + 1) * ((j : ℝ) + 1)⁻¹ := by
      rw [sub_eq_iff_eq_add.1 l, sub_eq_iff_eq_add.1 r]
      have : ((i : ℝ) + 1) ≠ 0 := by positivity
      have : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    linarith

lemma sum_range_eq_sum_fin_ite {c : ℕ} (hc : c ≤ n) (f : ℕ → ℝ) :
    ∑ t ∈ range c, f t = ∑ t : Fin n, if t.val < c then f t.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < c then f t else 0), ← sum_filter]
  congr 1
  ext t
  simp only [mem_range, mem_filter]
  omega

/-- Summing the increments along the merged order of two lists gives the total increase. -/
lemma path_sum (Φ : ℕ → ℕ → ℝ) (α β : Fin n → ℕ) (hα : ∀ m, α m ≤ n) (hβ : ∀ r, β r ≤ n)
    (hex : ∀ r m : Fin n, m.val < β r ↔ ¬ r.val < α m) :
    (∑ r : Fin n, (Φ (r.val + 1) (β r) - Φ r.val (β r)))
      + (∑ m : Fin n, (Φ (α m) (m.val + 1) - Φ (α m) m.val)) = Φ n n - Φ 0 0 := by
  set D : ℕ → ℕ → ℝ := fun r m => Φ (r + 1) (m + 1) - Φ (r + 1) m - Φ r (m + 1) + Φ r m with hD
  have row : ∀ r c, ∑ m ∈ range c, D r m = (Φ (r + 1) c - Φ r c) - (Φ (r + 1) 0 - Φ r 0) := by
    intro r c
    rw [← sum_range_sub (fun m => Φ (r + 1) m - Φ r m)]
    exact sum_congr rfl fun m _ => by simp only [hD]; ring
  have col : ∀ m c, ∑ r ∈ range c, D r m = (Φ c (m + 1) - Φ c m) - (Φ 0 (m + 1) - Φ 0 m) := by
    intro m c
    rw [← sum_range_sub (fun r => Φ r (m + 1) - Φ r m)]
    exact sum_congr rfl fun r _ => by simp only [hD]; ring
  have e1 : ∀ r : Fin n, Φ (r.val + 1) (β r) - Φ r.val (β r)
      = (Φ (r.val + 1) 0 - Φ r.val 0) + ∑ m : Fin n, if m.val < β r then D r.val m.val else 0 := by
    intro r
    rw [← sum_range_eq_sum_fin_ite (hβ r) (D r.val), row]; ring
  have e2 : ∀ m : Fin n, Φ (α m) (m.val + 1) - Φ (α m) m.val
      = (Φ 0 (m.val + 1) - Φ 0 m.val) + ∑ r : Fin n, if r.val < α m then D r.val m.val else 0 := by
    intro m
    rw [← sum_range_eq_sum_fin_ite (hα m) (fun r => D r m.val), col]; ring
  have t1 : ∑ r : Fin n, (Φ (r.val + 1) 0 - Φ r.val 0) = Φ n 0 - Φ 0 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => Φ (r + 1) 0 - Φ r 0), sum_range_sub (fun r => Φ r 0)]
  have t2 : ∑ m : Fin n, (Φ 0 (m.val + 1) - Φ 0 m.val) = Φ 0 n - Φ 0 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => Φ 0 (m + 1) - Φ 0 m), sum_range_sub (fun m => Φ 0 m)]
  have t3 : (∑ r : Fin n, ∑ m : Fin n, if m.val < β r then D r.val m.val else 0)
      + (∑ m : Fin n, ∑ r : Fin n, if r.val < α m then D r.val m.val else 0)
      = Φ n n - Φ n 0 - Φ 0 n + Φ 0 0 := by
    rw [sum_comm (f := fun (m r : Fin n) => if r.val < α m then D r.val m.val else 0),
      ← sum_add_distrib]
    have : ∀ r : Fin n, (∑ m : Fin n, if m.val < β r then D r.val m.val else 0)
        + (∑ m : Fin n, if r.val < α m then D r.val m.val else 0) = ∑ m : Fin n, D r.val m.val := by
      intro r
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      by_cases h : r.val < α m
      · rw [if_pos h, if_neg (fun h' => (hex r m).1 h' h), zero_add]
      · rw [if_neg h, if_pos ((hex r m).2 h), add_zero]
    simp_rw [this]
    have inner : ∀ r : Fin n, ∑ m : Fin n, D r.val m.val
        = (Φ (r.val + 1) n - Φ r.val n) - (Φ (r.val + 1) 0 - Φ r.val 0) := by
      intro r
      rw [Fin.sum_univ_eq_sum_range (D r.val), row]
    simp_rw [inner]
    rw [sum_sub_distrib, t1,
      Fin.sum_univ_eq_sum_range (fun r => Φ (r + 1) n - Φ r n), sum_range_sub (fun r => Φ r n)]
    ring
  rw [sum_congr rfl fun r _ => e1 r, sum_congr rfl fun m _ => e2 m, sum_add_distrib,
    sum_add_distrib, t1, t2]
  linarith

/-! ## The first estimator: sorted lists -/

lemma Q_eq_factorial {k i j : ℕ} (h : ∀ π : Perm (Fin n), M π i j < k) :
    Q (n := n) k i j = n.factorial := by
  unfold Q
  rw [filter_true_of_mem fun π _ => h π, card_univ, Fintype.card_perm, Fintype.card_fin]

lemma Q_zero_right {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : Q (n := n) k i 0 = n.factorial := by
  refine Q_eq_factorial fun π => ?_
  have : M π i 0 = 0 := by simp [M]
  omega

lemma Phi_total {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Phi n k n n - Phi n k 0 0 = n.factorial * (H n + H (k - 1)) := by
  have h0 : Phi n k 0 0 = 0 := by simp [Phi]
  have hfull : ∀ m ∈ range n, Q (n := n) k n (m + 1) * ((m : ℝ) + 1)⁻¹
      = if m < k - 1 then (n.factorial : ℝ) * ((m : ℝ) + 1)⁻¹ else 0 := by
    intro m hm
    rw [mem_range] at hm
    have hM : ∀ π : Perm (Fin n), M π n (m + 1) = m + 1 := by
      intro π
      unfold M
      have : ({r : Fin n | r.val < n ∧ (π r).val < m + 1} : Finset (Fin n))
          = ({r : Fin n | π r ∈ Iic (⟨m, hm⟩ : Fin n)} : Finset (Fin n)) := by
        refine filter_congr fun r _ => ?_
        simp only [r.isLt, true_and, mem_Iic, Fin.le_def]
        omega
      rw [this, card_filter_comp π (fun r => r ∈ Iic (⟨m, hm⟩ : Fin n)), filter_univ_mem,
        Fin.card_Iic]
    split_ifs with h
    · rw [Q_eq_factorial fun π => by rw [hM]; omega]
    · have : Q (n := n) k n (m + 1) = 0 := by
        unfold Q
        rw [filter_false_of_mem fun π _ => by rw [hM]; omega]
        simp
      rw [this, zero_mul]
  rw [h0, sub_zero]
  unfold Phi
  rw [sum_congr rfl hfull, ← sum_filter]
  have : {m ∈ range n | m < k - 1} = range (k - 1) := by
    ext m; simp only [mem_filter, mem_range]; omega
  rw [this, mul_add]
  unfold H
  rw [mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun r _ => by rw [Q_zero_right hk]) rfl

lemma H_card_below {f : Fin n → ℝ} (hf : StrictMono f) (e : ℝ) :
    H #{j | f j < e} = ∑ r : Fin n, if f r < e then ((r.val : ℝ) + 1)⁻¹ else 0 := by
  unfold H
  rw [sum_range_eq_sum_fin_ite (n := n) (le_trans (card_le_univ _) (by simp))
    (fun t => ((t : ℝ) + 1)⁻¹)]
  refine sum_congr rfl fun r _ => ?_
  exact if_congr (lt_card_filter_iff hf (· < e) (fun x y h h' => lt_of_le_of_lt h h') r) rfl rfl

section sorted
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {A B : Fin n → ℝ}
  (hA : StrictMono A) (hB : StrictMono B) (hAB : ∀ i m, A i ≠ B m)

include hk hkn hA hB hAB in
lemma sorted_sum1 :
    ∑ π : Perm (Fin n), (H (nX k A (B ∘ π)) + H (nY k A (B ∘ π)))
      = n.factorial * (H n + H (k - 1)) := by
  set β : Fin n → ℕ := fun r => #{m | B m < A r} with hβ
  set α : Fin n → ℕ := fun m => #{r | A r < B m} with hα
  have hβ' : ∀ r m : Fin n, m.val < β r ↔ B m < A r := fun r m =>
    lt_card_filter_iff hB (· < A r) (fun x y h h' => lt_of_le_of_lt h h') m
  have hα' : ∀ r m : Fin n, r.val < α m ↔ A r < B m := fun r m =>
    lt_card_filter_iff hA (· < B m) (fun x y h h' => lt_of_le_of_lt h h') r
  have hx : ∀ (π : Perm (Fin n)) (r : Fin n),
      A r < kth k (joint A (B ∘ π)) ↔ M π (r.val + 1) (β r) < k := by
    intro π r
    rw [lt_kth_iff hk hkn]
    unfold M
    have : ({l | joint A (B ∘ π) l ≤ A r} : Finset (Fin n))
        = ({l : Fin n | l.val < r.val + 1 ∧ (π l).val < β r} : Finset (Fin n)) := by
      refine filter_congr fun l _ => ?_
      simp only [joint, Function.comp_apply, max_le_iff]
      rw [hA.le_iff_le, hβ', Fin.le_def, Nat.lt_succ_iff]
      exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h (hAB _ _).symm, le_of_lt⟩
    rw [this]
  have hy : ∀ (π : Perm (Fin n)) (m : Fin n),
      B m < kth k (joint A (B ∘ π)) ↔ M π (α m) (m.val + 1) < k := by
    intro π m
    rw [lt_kth_iff hk hkn]
    unfold M
    have : ({l | joint A (B ∘ π) l ≤ B m} : Finset (Fin n))
        = ({l : Fin n | l.val < α m ∧ (π l).val < m.val + 1} : Finset (Fin n)) := by
      refine filter_congr fun l _ => ?_
      simp only [joint, Function.comp_apply, max_le_iff]
      rw [hB.le_iff_le, hα', Fin.le_def, Nat.lt_succ_iff]
      exact and_congr_left fun _ => ⟨fun h => lt_of_le_of_ne h (hAB _ _), le_of_lt⟩
    rw [this]
  have sumQ : ∀ (i j : ℕ) (c : ℝ),
      (∑ π : Perm (Fin n), if M π i j < k then c else 0) = Q (n := n) k i j * c := by
    intro i j c
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have sx : ∑ π : Perm (Fin n), H (nX k A (B ∘ π))
      = ∑ r : Fin n, (Phi n k (r.val + 1) (β r) - Phi n k r.val (β r)) := by
    unfold nX
    simp_rw [H_card_below hA, hx]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sumQ, Phi_down hk r.isLt (le_trans (card_le_univ _) (by simp))]
  have sy : ∑ π : Perm (Fin n), H (nY k A (B ∘ π))
      = ∑ m : Fin n, (Phi n k (α m) (m.val + 1) - Phi n k (α m) m.val) := by
    have h1 : ∀ π : Perm (Fin n), nY k A (B ∘ π) = #{m | B m < kth k (joint A (B ∘ π))} :=
      fun π => card_filter_comp π (fun m => B m < kth k (joint A (B ∘ π)))
    simp_rw [h1, H_card_below hB, hy]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sumQ, Phi_right]
  rw [sum_add_distrib, sx, sy, path_sum (Phi n k) α β, Phi_total hk hkn]
  · exact fun m => le_trans (card_le_univ _) (by simp)
  · exact fun r => le_trans (card_le_univ _) (by simp)
  · intro r m
    rw [hβ', hα', not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hAB _ _).symm⟩

end sorted

/-! ## The second estimator: sorted lists -/

/-- A quantity of a `k`-subset that is invariant under relabelling inside `J`: the fibres of
`S : X → Finset` over the `k`-subsets of `J` all have the same size. -/
lemma sum_over_subsets {X : Type*} [DecidableEq X] (E : Finset X) (S : X → Finset (Fin n))
    (J : Finset (Fin n)) (k : ℕ) (hS : ∀ π ∈ E, S π ∈ J.powersetCard k)
    (inv : ∀ x ∈ J, ∀ y ∈ J, ∃ g : X ≃ X, (∀ π, g π ∈ E ↔ π ∈ E) ∧
      ∀ π ∈ E, S (g π) = (S π).image (swap x y)) :
    ∃ c : ℕ, ∀ f : Finset (Fin n) → ℝ,
      ∑ π ∈ E, f (S π) = c * ∑ T ∈ J.powersetCard k, f T := by
  set c : Finset (Fin n) → ℕ := fun T => #{π ∈ E | S π = T} with hc
  have step : ∀ T, ∀ x ∈ J, ∀ y ∈ J, c T = c (T.image (swap x y)) := by
    intro T x hx y hy
    obtain ⟨g, hg, hgS⟩ := inv x hx y hy
    refine card_equiv g fun π => ?_
    simp only [mem_filter, hg]
    refine and_congr_right fun hπ => ?_
    rw [hgS π hπ]
    exact (image_injective (swap x y).injective).eq_iff.symm
  have const : ∀ T ∈ J.powersetCard k, ∀ U ∈ J.powersetCard k, c T = c U := by
    intro T hT U hU
    induction h : #(T \ U) using Nat.strong_induction_on generalizing T with
    | _ d ih =>
      rw [mem_powersetCard] at hT hU
      by_cases hTU : T ⊆ U
      · rw [eq_of_subset_of_card_le hTU (by omega)]
      obtain ⟨x, hxT, hxU⟩ := not_subset.1 hTU
      have hUT : ¬ U ⊆ T := fun hUT => hTU (eq_of_subset_of_card_le hUT (by omega)).ge
      obtain ⟨y, hyU, hyT⟩ := not_subset.1 hUT
      have hx : x ∈ J := hT.1 hxT
      have hy : y ∈ J := hU.1 hyU
      have himg : T.image (swap x y) = insert y (T.erase x) := by
        ext z
        simp only [mem_image, mem_insert, mem_erase]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases hwx : w = x
          · exact Or.inl (by rw [hwx, swap_apply_left])
          · have hwy : w ≠ y := fun h => hyT (h ▸ hw)
            rw [swap_apply_of_ne_of_ne hwx hwy]
            exact Or.inr ⟨hwx, hw⟩
        · rintro (rfl | ⟨hzx, hz⟩)
          · exact ⟨x, hxT, swap_apply_left _ _⟩
          · have hzy : z ≠ y := fun h => hyT (h ▸ hz)
            exact ⟨z, hz, swap_apply_of_ne_of_ne hzx hzy⟩
      rw [step T x hx y hy]
      refine ih _ ?_ _ ?_ rfl
      · rw [← h, himg]
        refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
        · simp only [mem_sdiff, mem_insert, mem_erase] at hz ⊢
          rcases hz with ⟨rfl | ⟨_, hz⟩, hzU⟩
          · exact absurd hyU hzU
          · exact ⟨hz, hzU⟩
        · have := hsub (mem_sdiff.2 ⟨hxT, hxU⟩)
          simp only [mem_sdiff, mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at this
          exact hyT (this.1 ▸ hxT)
      · rw [mem_powersetCard]
        refine ⟨fun z hz => ?_, by rw [card_image_of_injective _ (swap x y).injective, hT.2]⟩
        rw [himg, mem_insert, mem_erase] at hz
        rcases hz with rfl | ⟨_, hz⟩
        · exact hy
        · exact hT.1 hz
  have main : ∀ f : Finset (Fin n) → ℝ,
      ∑ π ∈ E, f (S π) = ∑ T ∈ J.powersetCard k, (c T : ℝ) * f T := by
    intro f
    rw [← sum_fiberwise_of_maps_to hS]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_congr rfl (g := fun _ => f T) fun π hπ => by rw [(mem_filter.1 hπ).2],
      sum_const, nsmul_eq_mul]
  by_cases hne : (J.powersetCard k).Nonempty
  · obtain ⟨T0, hT0⟩ := hne
    refine ⟨c T0, fun f => ?_⟩
    rw [main, mul_sum]
    exact sum_congr rfl fun T hT => by rw [const T hT T0 hT0]
  · refine ⟨0, fun f => ?_⟩
    rw [main, not_nonempty_iff_eq_empty.1 hne]
    simp

lemma sum_choose_pred {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ∑ t ∈ range j, t.choose (k - 1) = j.choose k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
    rfl

lemma sum_choose_div {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ∑ t ∈ range j, ((t + 1).choose k : ℝ) * ((t : ℝ) + 1)⁻¹ = j.choose k / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have : ∀ t ∈ range j, ((t + 1).choose k : ℝ) * ((t : ℝ) + 1)⁻¹ = (t.choose (k - 1) : ℝ) / k := by
    intro t _
    have h := Nat.add_one_mul_choose_eq t (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    have h' : ((t : ℝ) + 1) * (t.choose (k - 1)) = (t + 1).choose k * k := by exact_mod_cast h
    have ht : ((t : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    linear_combination -h'
  rw [sum_congr rfl this, ← sum_div, ← sum_choose_pred hk j]
  push_cast
  rfl

section sorted
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {A B : Fin n → ℝ}
  (hA : StrictMono A) (hB : StrictMono B) (hAB : ∀ i m, A i ≠ B m)

include hA hB hAB in
lemma joint_inj (π : Perm (Fin n)) : Function.Injective (joint A (B ∘ π)) := by
  intro p q h
  simp only [joint, Function.comp_apply] at h
  rcases max_choice (A p) (B (π p)) with hp | hp <;>
    rcases max_choice (A q) (B (π q)) with hq | hq <;> rw [hp, hq] at h
  · exact hA.injective h
  · exact absurd h (hAB _ _)
  · exact absurd h.symm (hAB _ _)
  · exact π.injective (hB.injective h)

/-- The shortfall of `H (m - 1)` against `H n`, summed over both coordinates. -/
noncomputable def deficit (k : ℕ) (a b : Fin n → ℝ) : ℝ :=
  (H (nX k a b) - H (mX k a b - 1)) + (H (nY k a b) - H (mY k a b - 1))

include hk hkn hA hB hAB in
/-- The case where the `k`-th joint distance is the X-distance of rank `i`. -/
lemma sum_deficit_event (i : Fin n) :
    ∑ π ∈ ({π : Perm (Fin n) | A i = kth k (joint A (B ∘ π))} : Finset _), deficit k A (B ∘ π)
      = #{π : Perm (Fin n) | A i = kth k (joint A (B ∘ π))} / (k : ℝ) := by
  set E : Finset (Perm (Fin n)) := {π | A i = kth k (joint A (B ∘ π))} with hE
  set j : ℕ := #{m | B m < A i} with hj
  set J : Finset (Fin n) := {m | B m < A i} with hJ
  have hJmem : ∀ m : Fin n, m ∈ J ↔ m.val < j := by
    intro m
    rw [hJ, mem_filter]
    simp only [mem_univ, true_and]
    exact (lt_card_filter_iff hB (· < A i) (fun x y h h' => lt_of_le_of_lt h h') m).symm
  have hjn : j ≤ n := le_trans (card_le_univ _) (by simp)
  -- description of the event
  have hbelow : ∀ π : Perm (Fin n), ({l | joint A (B ∘ π) l < A i} : Finset (Fin n))
      = ({l | l < i ∧ π l ∈ J} : Finset (Fin n)) := by
    intro π
    refine filter_congr fun l _ => ?_
    rw [joint, Function.comp_apply, max_lt_iff, hA.lt_iff_lt, hJ, mem_filter]
    simp
  have hEmem : ∀ π, π ∈ E ↔ π i ∈ J ∧ #{l | l < i ∧ π l ∈ J} = k - 1 := by
    intro π
    have hJi : π i ∈ J ↔ B (π i) < A i := by simp [hJ]
    rw [hE, mem_filter, hJi]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint A (B ∘ π))
      have hpA : joint A (B ∘ π) p = A i := hp.trans h.symm
      have hpi : p = i := by
        rcases max_choice (A p) (B (π p)) with hc | hc <;> rw [joint, Function.comp_apply, hc] at hpA
        · exact hA.injective hpA
        · exact absurd hpA.symm (hAB _ _)
      subst hpi
      have hlt : B (π p) < A p := by
        have : B (π p) ≤ A p := le_trans (le_max_right _ _) hpA.le
        exact lt_of_le_of_ne this (hAB _ _).symm
      refine ⟨hlt, ?_⟩
      have := (eq_kth_iff hk hkn (joint_inj hA hB hAB π) p).1 hp
      rwa [hpA, hbelow] at this
    · rintro ⟨h1, h2⟩
      have hd : joint A (B ∘ π) i = A i := max_eq_left h1.le
      rw [← hd]
      apply (eq_kth_iff hk hkn (joint_inj hA hB hAB π) i).2
      rw [hd, hbelow, h2]
  set N : Perm (Fin n) → Finset (Fin n) := fun π => insert i ({l | l < i ∧ π l ∈ J} : Finset (Fin n)) with hN
  set S : Perm (Fin n) → Finset (Fin n) := fun π => (N π).image π with hSdef
  have hSsub : ∀ π ∈ E, S π ∈ J.powersetCard k := by
    intro π hπ
    obtain ⟨h1, h2⟩ := (hEmem π).1 hπ
    rw [mem_powersetCard]
    constructor
    · intro m hm
      simp only [hSdef, hN, mem_image, mem_insert, mem_filter, mem_univ, true_and] at hm
      obtain ⟨l, rfl | ⟨_, hl⟩, rfl⟩ := hm
      exacts [h1, hl]
    · rw [hSdef]
      simp only
      rw [card_image_of_injective _ π.injective, hN]
      simp only
      rw [card_insert_of_notMem (by simp), h2]
      omega
  -- the value of the deficit on the event
  have hval : ∀ π ∈ E, deficit k A (B ∘ π)
      = ∑ t ∈ range j, (if S π ⊆ ({m | m.val < t + 1} : Finset (Fin n)) then (1 : ℝ) else 0)
          * ((t : ℝ) + 1)⁻¹ := by
    intro π hπ
    obtain ⟨h1, _⟩ := (hEmem π).1 hπ
    have he : A i = kth k (joint A (B ∘ π)) := (mem_filter.1 hπ).2
    have hnbrs : nbrs k A (B ∘ π) = N π := by
      ext l
      simp only [nbrs, hN, mem_filter, mem_univ, true_and, mem_insert, ← he, joint,
        Function.comp_apply, max_le_iff, hA.le_iff_le]
      have hBA : B (π l) ≤ A i ↔ π l ∈ J := by
        rw [hJ, mem_filter]
        simp only [mem_univ, true_and]
        exact ⟨fun h => lt_of_le_of_ne h (hAB _ _).symm, le_of_lt⟩
      rw [hBA, le_iff_lt_or_eq]
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [Or.inr ⟨h, h'⟩, Or.inl h]
      · rintro (rfl | ⟨h, h'⟩)
        exacts [⟨Or.inr rfl, h1⟩, ⟨Or.inl h, h'⟩]
    have hne : (N π).Nonempty := ⟨i, mem_insert_self _ _⟩
    have hex : maxOn (N π) A = A i := by
      rw [maxOn, dite_eq_left hne]
      refine le_antisymm (sup'_le _ _ fun l hl => ?_) (le_sup' A (mem_insert_self _ _))
      simp only [hN, mem_insert, mem_filter, mem_univ, true_and] at hl
      rcases hl with rfl | ⟨hl, _⟩
      exacts [le_rfl, (hA hl).le]
    have hnX : nX k A (B ∘ π) = i.val := by
      unfold nX
      rw [← he]
      have : ({l | A l < A i} : Finset (Fin n)) = Iio i := by
        ext l; simp [hA.lt_iff_lt]
      rw [this, Fin.card_Iio]
    have hmX : mX k A (B ∘ π) = i.val + 1 := by
      unfold mX
      rw [hnbrs, hex]
      have : ({l | A l ≤ A i} : Finset (Fin n)) = Iic i := by
        ext l; simp [hA.le_iff_le]
      rw [this, Fin.card_Iic]
    have hnY : nY k A (B ∘ π) = j := by
      unfold nY
      rw [← he]
      exact card_filter_comp π (fun m => B m < A i)
    have hSne : (S π).Nonempty := hne.image _
    set L := (S π).max' hSne with hL
    have hey : maxOn (N π) (B ∘ π) = B L := by
      rw [maxOn, dite_eq_left hne]
      refine le_antisymm (sup'_le _ _ fun l hl => ?_) ?_
      · exact hB.monotone (le_max' _ _ (mem_image_of_mem _ hl))
      · obtain ⟨l, hl, hlL⟩ := mem_image.1 ((S π).max'_mem hSne)
        rw [hL, ← hlL]
        exact le_sup' (B ∘ π) hl
    have hmY : mY k A (B ∘ π) = L.val + 1 := by
      unfold mY
      rw [hnbrs, hey]
      refine (card_filter_comp π (fun m => B m ≤ B L)).trans ?_
      have : ({m | B m ≤ B L} : Finset (Fin n)) = Iic L := by
        ext m; simp [hB.le_iff_le]
      rw [this, Fin.card_Iic]
    have hLj : L.val < j := (hJmem L).1 ((mem_powersetCard.1 (hSsub π hπ)).1 ((S π).max'_mem hSne))
    have hsub : ∀ t : ℕ, S π ⊆ ({m | m.val < t + 1} : Finset (Fin n)) ↔ ¬ t < L.val := by
      intro t
      constructor
      · intro h
        have := h ((S π).max'_mem hSne)
        simp only [mem_filter, mem_univ, true_and, ← hL] at this
        omega
      · intro h m hm
        have : m.val ≤ L.val := le_max' _ _ hm
        simp only [mem_filter, mem_univ, true_and]
        omega
    unfold deficit
    rw [hnX, hmX, hnY, hmY, Nat.add_sub_cancel, Nat.add_sub_cancel, sub_self, zero_add]
    unfold H
    rw [← sum_range_add_sum_Ico _ hLj.le, add_sub_cancel_left]
    simp_rw [hsub, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  -- relabelling Y-ranks inside `J` preserves the event
  have inv : ∀ x ∈ J, ∀ y ∈ J, ∃ g : Perm (Fin n) ≃ Perm (Fin n), (∀ π, g π ∈ E ↔ π ∈ E) ∧
      ∀ π ∈ E, S (g π) = (S π).image (swap x y) := by
    intro x hx y hy
    have hsw : ∀ m, swap x y m ∈ J ↔ m ∈ J := by
      intro m
      rcases eq_or_ne m x with rfl | hmx
      · rw [swap_apply_left]; exact iff_of_true hy hx
      rcases eq_or_ne m y with rfl | hmy
      · rw [swap_apply_right]; exact iff_of_true hx hy
      rw [swap_apply_of_ne_of_ne hmx hmy]
    refine ⟨Equiv.mulLeft (swap x y), fun π => ?_, fun π _ => ?_⟩
    · simp only [coe_mulLeft, hEmem, Perm.mul_apply, hsw]
    · simp only [hSdef, hN, coe_mulLeft, Perm.mul_apply, hsw, image_image]
      rfl
  obtain ⟨c, hc⟩ := sum_over_subsets E S J k hSsub inv
  have hcardJ : #J = j := rfl
  have hcard : (#E : ℝ) = c * j.choose k := by
    have := hc (fun _ => 1)
    simpa [card_powersetCard, hcardJ] using this
  have hcount : ∀ t ∈ range j,
      ∑ T ∈ J.powersetCard k, (if T ⊆ ({m | m.val < t + 1} : Finset (Fin n)) then (1 : ℝ) else 0)
        = (t + 1).choose k := by
    intro t ht
    rw [mem_range] at ht
    rw [sum_boole]
    have : {T ∈ J.powersetCard k | T ⊆ ({m | m.val < t + 1} : Finset (Fin n))}
        = ({m | m.val < t + 1} : Finset (Fin n)).powersetCard k := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        refine ⟨⟨fun m hm => ?_, h⟩, h'⟩
        have := h' hm
        simp only [mem_filter, mem_univ, true_and] at this
        exact (hJmem m).2 (by omega)
    have hcardT : #({m | m.val < t + 1} : Finset (Fin n)) = t + 1 := by
      have htn : t < n := by omega
      have : ({m | m.val < t + 1} : Finset (Fin n)) = Iic ⟨t, htn⟩ := by
        ext m; simp [Fin.le_def]
      rw [this, Fin.card_Iic]
    rw [this, card_powersetCard, hcardT]
  rw [sum_congr rfl hval, sum_comm, hcard, mul_div_assoc, ← sum_choose_div hk j, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_mul,
    hc (fun T => if T ⊆ ({m | m.val < t + 1} : Finset (Fin n)) then (1 : ℝ) else 0),
    hcount t ht, mul_assoc]

end sorted

section sorted
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {A B : Fin n → ℝ}
  (hA : StrictMono A) (hB : StrictMono B) (hAB : ∀ i m, A i ≠ B m)

include hk hkn hA hB hAB in
lemma sorted_sum_deficit :
    ∑ π : Perm (Fin n), deficit k A (B ∘ π) = n.factorial / (k : ℝ) := by
  set e : Perm (Fin n) → ℝ := fun π => kth k (joint A (B ∘ π)) with he
  have split : ∀ (π : Perm (Fin n)) (c : ℝ),
      c = (∑ i, if A i = e π then c else 0) + ∑ m, if B m = e π then c else 0 := by
    intro π c
    obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint A (B ∘ π))
    change joint A (B ∘ π) p = e π at hp
    rcases max_choice (A p) (B (π p)) with h | h <;> rw [joint, Function.comp_apply, h] at hp <;>
      rw [← hp]
    · simp [hA.injective.eq_iff, fun m => (hAB p m).symm]
    · simp [hB.injective.eq_iff, hAB]
  -- the Y-events are the X-events of the inverse matching with the two lists exchanged
  have swapd : ∀ π : Perm (Fin n), joint B (A ∘ ⇑π⁻¹) = joint A (B ∘ π) ∘ ⇑π⁻¹ := by
    intro π
    funext q
    simp [joint, max_comm]
  have eswap : ∀ π : Perm (Fin n), kth k (joint B (A ∘ ⇑π⁻¹)) = e π := by
    intro π
    rw [swapd, kth_comp hk hkn]
  have dswap : ∀ π : Perm (Fin n), deficit k B (A ∘ ⇑π⁻¹) = deficit k A (B ∘ π) := by
    intro π
    have h1 : B = (B ∘ π) ∘ ⇑π⁻¹ := by funext q; simp
    have hX : nX k B (A ∘ ⇑π⁻¹) = nY k A (B ∘ π) := by
      conv_lhs => rw [h1]
      rw [nX_comp hk hkn, nX_swap]
    have hY : nY k B (A ∘ ⇑π⁻¹) = nX k A (B ∘ π) := by
      conv_lhs => rw [h1]
      rw [nY_comp hk hkn, nY_swap]
    have hX' : mX k B (A ∘ ⇑π⁻¹) = mY k A (B ∘ π) := by
      conv_lhs => rw [h1]
      rw [mX_comp hk hkn, mX_swap]
    have hY' : mY k B (A ∘ ⇑π⁻¹) = mX k A (B ∘ π) := by
      conv_lhs => rw [h1]
      rw [mY_comp hk hkn, mY_swap]
    unfold deficit
    rw [hX, hY, hX', hY', add_comm]
  have Xev : ∀ i, (∑ π : Perm (Fin n), if A i = e π then deficit k A (B ∘ π) else 0)
      = ∑ π : Perm (Fin n), (if A i = e π then (1 : ℝ) else 0) / k := by
    intro i
    rw [← sum_filter, ← sum_div, sum_boole]
    exact sum_deficit_event hk hkn hA hB hAB i
  have Yev : ∀ m, (∑ π : Perm (Fin n), if B m = e π then deficit k A (B ∘ π) else 0)
      = ∑ π : Perm (Fin n), (if B m = e π then (1 : ℝ) else 0) / k := by
    intro m
    have h := sum_deficit_event hk hkn hB hA (fun i m => (hAB m i).symm) m
    have reidx : ∀ g : Perm (Fin n) → ℝ, ∑ π : Perm (Fin n), g π⁻¹ = ∑ π, g π :=
      fun g => Equiv.sum_comp (Equiv.inv (Perm (Fin n))) g
    rw [← sum_div, sum_boole, ← sum_filter]
    have l : (∑ π ∈ ({π : Perm (Fin n) | B m = e π} : Finset _), deficit k A (B ∘ π))
        = ∑ π ∈ ({π : Perm (Fin n) | B m = kth k (joint B (A ∘ π))} : Finset _),
            deficit k B (A ∘ π) := by
      rw [sum_filter, sum_filter, ← reidx (fun π => if B m = kth k (joint B (A ∘ π)) then
        deficit k B (A ∘ π) else 0)]
      simp_rw [eswap, dswap]
    have r : #({π : Perm (Fin n) | B m = e π} : Finset _)
        = #({π : Perm (Fin n) | B m = kth k (joint B (A ∘ π))} : Finset _) := by
      refine card_equiv (Equiv.inv (Perm (Fin n))) fun π => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply, eswap]
    rw [l, r]
    exact h
  calc ∑ π : Perm (Fin n), deficit k A (B ∘ π)
      = ∑ π : Perm (Fin n), ((∑ i, if A i = e π then deficit k A (B ∘ π) else 0)
          + ∑ m, if B m = e π then deficit k A (B ∘ π) else 0) :=
        sum_congr rfl fun π _ => split π (deficit k A (B ∘ π))
    _ = (∑ i, ∑ π : Perm (Fin n), if A i = e π then deficit k A (B ∘ π) else 0)
          + ∑ m, ∑ π : Perm (Fin n), if B m = e π then deficit k A (B ∘ π) else 0 := by
        rw [sum_add_distrib]
        congr 1 <;> exact sum_comm
    _ = (∑ i, ∑ π : Perm (Fin n), (if A i = e π then (1 : ℝ) else 0) / k)
          + ∑ m, ∑ π : Perm (Fin n), (if B m = e π then (1 : ℝ) else 0) / k := by
        rw [sum_congr rfl fun i _ => Xev i, sum_congr rfl fun m _ => Yev m]
    _ = ∑ π : Perm (Fin n), ((∑ i, if A i = e π then (1 : ℝ) else 0)
          + ∑ m, if B m = e π then (1 : ℝ) else 0) / k := by
        simp_rw [add_div, sum_div, sum_add_distrib]
        congr 1 <;> exact sum_comm
    _ = ∑ π : Perm (Fin n), (1 : ℝ) / k := sum_congr rfl fun π _ => by rw [← split π 1]
    _ = n.factorial / (k : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

end sorted

/-! ## Unsorted lists -/

lemma sum_matchings_sort {a b : Fin n → ℝ} (hab : Function.Injective (Sum.elim a b)) :
    ∃ A B : Fin n → ℝ, StrictMono A ∧ StrictMono B ∧ (∀ i m, A i ≠ B m) ∧
      ∀ f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        (∀ (a' b' : Fin n → ℝ) (s : Perm (Fin n)), f (a' ∘ s) (b' ∘ s) = f a' b') →
          ∑ π : Perm (Fin n), f a (b ∘ π) = ∑ π : Perm (Fin n), f A (B ∘ π) := by
  have ha : Function.Injective a := fun i j h => Sum.inl_injective (hab (by simpa using h))
  have hb : Function.Injective b := fun i j h => Sum.inr_injective (hab (by simpa using h))
  set s := Tuple.sort a with hs
  set t := Tuple.sort b with ht
  refine ⟨a ∘ s, b ∘ t, (Tuple.monotone_sort a).strictMono_of_injective (ha.comp s.injective),
    (Tuple.monotone_sort b).strictMono_of_injective (hb.comp t.injective), fun i m h => ?_,
    fun f hf => ?_⟩
  · have : (Sum.inl (s i) : Fin n ⊕ Fin n) = Sum.inr (t m) := hab (by simpa using h)
    exact Sum.inl_ne_inr this
  · have : ∀ π : Perm (Fin n), f a (b ∘ π) = f (a ∘ s) ((b ∘ t) ∘ ⇑(t⁻¹ * π * s)) := by
      intro π
      rw [← hf a (b ∘ π) s]
      congr 1
      funext q
      simp [Perm.mul_apply]
    rw [sum_congr rfl fun π _ => this π]
    exact Equiv.sum_comp ((Equiv.mulLeft t⁻¹).trans (Equiv.mulRight s))
      (fun π : Perm (Fin n) => f (a ∘ s) ((b ∘ t) ∘ π))

section main
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {a b : Fin n → ℝ}
  (hab : Function.Injective (Sum.elim a b))
include hk hkn hab

/-- Formula (3): the sum over all matchings for the first estimator. -/
theorem sum_matchings_first :
    ∑ π : Perm (Fin n), (H (nX k a (b ∘ π)) + H (nY k a (b ∘ π)))
      = n.factorial * (H n + H (k - 1)) := by
  obtain ⟨A, B, hA, hB, hAB, h⟩ := sum_matchings_sort hab
  rw [h (fun a b => H (nX k a b) + H (nY k a b)) fun a' b' s => by
    simp only [nX_comp hk hkn, nY_comp hk hkn]]
  exact sorted_sum1 hk hkn hA hB hAB

/-- Section 3: the sum over all matchings for the second estimator. -/
theorem sum_matchings_second :
    ∑ π : Perm (Fin n), (H (mX k a (b ∘ π) - 1) + H (mY k a (b ∘ π) - 1))
      = n.factorial * (H n + H (k - 1) - 1 / k) := by
  have hd : ∑ π : Perm (Fin n), deficit k a (b ∘ π) = n.factorial / (k : ℝ) := by
    obtain ⟨A, B, hA, hB, hAB, h⟩ := sum_matchings_sort hab
    rw [h (deficit k) fun a' b' s => by
      simp only [deficit, nX_comp hk hkn, nY_comp hk hkn, mX_comp hk hkn, mY_comp hk hkn]]
    exact sorted_sum_deficit hk hkn hA hB hAB
  have : ∀ π : Perm (Fin n), H (mX k a (b ∘ π) - 1) + H (mY k a (b ∘ π) - 1)
      = (H (nX k a (b ∘ π)) + H (nY k a (b ∘ π))) - deficit k a (b ∘ π) := by
    intro π; unfold deficit; ring
  rw [sum_congr rfl fun π _ => this π, sum_sub_distrib, sum_matchings_first hk hkn hab, hd]
  ring

end main

end SB10
