import LCOAL.Eppf

/-! The process has the law given by the block-size recursion. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} {θ : ℝ}

/-- Lineages carry disjoint nonempty sets of individuals. -/
def Lin (L : Finset (Finset ℕ)) : Prop := ∅ ∉ L ∧ (L : Set (Finset ℕ)).PairwiseDisjoint id

/-- `π` is a partition into unions of lineages. -/
def Coarse (L π : Finset (Finset ℕ)) : Prop :=
  Lin π ∧ (∀ ℓ ∈ L, ∃ B ∈ π, ℓ ⊆ B) ∧ π.biUnion id = L.biUnion id

/-- Number of lineages in the class `B`. -/
def cnt (L : Finset (Finset ℕ)) (B : Finset ℕ) : ℕ := (L.filter (· ⊆ B)).card

def merge (L T : Finset (Finset ℕ)) : Finset (Finset ℕ) := insert (T.biUnion id) (L \ T)

lemma Lin.eq {L : Finset (Finset ℕ)} (h : Lin L) {A B : Finset ℕ} (hA : A ∈ L) (hB : B ∈ L) {i : ℕ}
    (ha : i ∈ A) (hb : i ∈ B) : A = B := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.2 hA hB hne) ha hb

lemma Lin.of_eq {L : Finset (Finset ℕ)} (h0 : ∅ ∉ L) (h : ∀ A ∈ L, ∀ B ∈ L, ∀ i, i ∈ A → i ∈ B → A = B) : Lin L :=
  ⟨h0, fun A hA B hB hne => Finset.disjoint_left.2 fun i ha hb => hne (h A hA B hB i ha hb)⟩

lemma Lin.nonempty {L : Finset (Finset ℕ)} (h : Lin L) {A : Finset ℕ} (hA : A ∈ L) : A.Nonempty :=
  nonempty_iff_ne_empty.2 fun e => h.1 (e ▸ hA)

lemma Lin.erase {L : Finset (Finset ℕ)} (h : Lin L) (A : Finset ℕ) : Lin (L.erase A) :=
  Lin.of_eq (fun h0 => h.1 (mem_of_mem_erase h0)) fun _ hA _ hB _ ha hb =>
    h.eq (mem_of_mem_erase hA) (mem_of_mem_erase hB) ha hb

lemma mem_U {T : Finset (Finset ℕ)} {i : ℕ} : i ∈ T.biUnion id ↔ ∃ A ∈ T, i ∈ A := by simp

lemma U_notMem {L T : Finset (Finset ℕ)} (h : Lin L) (hT : T ⊆ L) (hne : T.Nonempty) : T.biUnion id ∉ L \ T := by
  intro hm
  obtain ⟨A, hA⟩ := hne
  obtain ⟨i, hi⟩ := h.nonempty (hT hA)
  have hm' := mem_sdiff.1 hm
  have : A = T.biUnion id := h.eq (hT hA) hm'.1 hi (mem_U.2 ⟨A, hA, hi⟩)
  exact hm'.2 (this ▸ hA)

lemma Lin.merge {L T : Finset (Finset ℕ)} (h : Lin L) (hT : T ⊆ L) (hne : T.Nonempty) : Lin (merge L T) := by
  have aux : ∀ B ∈ L \ T, ∀ i, i ∈ T.biUnion id → i ∈ B → False := by
    intro B hB i hi hb
    obtain ⟨A, hA, ha⟩ := mem_U.1 hi
    have := h.eq (hT hA) (mem_sdiff.1 hB).1 ha hb
    exact (mem_sdiff.1 hB).2 (this ▸ hA)
  refine Lin.of_eq ?_ ?_
  · intro h0
    rcases mem_insert.1 h0 with e | h0
    · obtain ⟨A, hA⟩ := hne
      obtain ⟨i, hi⟩ := h.nonempty (hT hA)
      have : i ∈ T.biUnion id := mem_U.2 ⟨A, hA, hi⟩
      rw [← e] at this
      exact absurd this (notMem_empty i)
    · exact h.1 (mem_sdiff.1 h0).1
  · intro A hA B hB i ha hb
    rcases mem_insert.1 hA with rfl | hA <;> rcases mem_insert.1 hB with rfl | hB
    · rfl
    · exact (aux B hB i ha hb).elim
    · exact (aux A hA i hb ha).elim
    · exact h.eq (mem_sdiff.1 hA).1 (mem_sdiff.1 hB).1 ha hb

lemma merge_card {L T : Finset (Finset ℕ)} (h : Lin L) (hT : T ⊆ L) (hne : T.Nonempty) :
    (merge L T).card + T.card = L.card + 1 := by
  unfold merge
  rw [card_insert_of_notMem (U_notMem h hT hne)]
  have := card_sdiff_add_card_eq_card hT
  omega

lemma merge_U {L T : Finset (Finset ℕ)} (hT : T ⊆ L) : (merge L T).biUnion id = L.biUnion id := by
  ext i
  simp only [merge, mem_U, mem_insert, mem_sdiff]
  constructor
  · rintro ⟨A, rfl | hA, hi⟩
    · obtain ⟨B, hB, hb⟩ := mem_U.1 hi
      exact ⟨B, hT hB, hb⟩
    · exact ⟨A, hA.1, hi⟩
  · rintro ⟨A, hA, hi⟩
    by_cases hAT : A ∈ T
    · exact ⟨_, Or.inl rfl, mem_U.2 ⟨A, hAT, hi⟩⟩
    · exact ⟨A, Or.inr ⟨hA, hAT⟩, hi⟩

lemma coarse_merge_iff {L T π : Finset (Finset ℕ)} (hT : T ⊆ L) :
    Coarse (merge L T) π ↔ Coarse L π ∧ ∃ B ∈ π, ∀ ℓ ∈ T, ℓ ⊆ B := by
  unfold Coarse
  rw [merge_U hT]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨B, hB, hs⟩ := h2 _ (mem_insert_self _ _)
    have hs' : ∀ ℓ ∈ T, ℓ ⊆ B := fun ℓ hl i hi => hs (mem_U.2 ⟨ℓ, hl, hi⟩)
    refine ⟨⟨h1, fun ℓ hl => ?_, h3⟩, B, hB, hs'⟩
    by_cases hlT : ℓ ∈ T
    · exact ⟨B, hB, hs' ℓ hlT⟩
    · exact h2 ℓ (mem_insert_of_mem (mem_sdiff.2 ⟨hl, hlT⟩))
  · rintro ⟨⟨h1, h2, h3⟩, B, hB, hs⟩
    refine ⟨h1, fun ℓ hl => ?_, h3⟩
    rcases mem_insert.1 hl with rfl | hl
    · exact ⟨B, hB, fun i hi => by obtain ⟨A, hA, ha⟩ := mem_U.1 hi; exact hs A hA ha⟩
    · exact h2 ℓ (mem_sdiff.1 hl).1

lemma coarse_erase {L π : Finset (Finset ℕ)} (hL : Lin L) {ℓ : Finset ℕ} (h1 : ℓ ∈ L) (h2 : ℓ ∈ π) :
    Coarse (L.erase ℓ) (π.erase ℓ) ↔ Coarse L π := by
  constructor
  · rintro ⟨a, b, c⟩
    have hd : ∀ B ∈ π, ∀ i, i ∈ ℓ → i ∈ B → ℓ = B := by
      intro B hB i hi hb
      by_contra hne
      have : i ∈ (π.erase ℓ).biUnion id := mem_U.2 ⟨B, mem_erase.2 ⟨Ne.symm hne, hB⟩, hb⟩
      rw [c] at this
      obtain ⟨A, hA, ha⟩ := mem_U.1 this
      exact (mem_erase.1 hA).1 (hL.eq (mem_erase.1 hA).2 h1 ha hi)
    refine ⟨Lin.of_eq ?_ ?_, ?_, ?_⟩
    · intro h0
      by_cases e : ℓ = ∅
      · exact hL.1 (e ▸ h1)
      · exact a.1 (mem_erase.2 ⟨Ne.symm e, h0⟩)
    · intro A hA B hB i ha hb
      by_cases e1 : ℓ = A
      · subst e1; exact hd B hB i ha hb
      · by_cases e2 : ℓ = B
        · subst e2; exact (hd A hA i hb ha).symm
        · exact a.eq (mem_erase.2 ⟨Ne.symm e1, hA⟩) (mem_erase.2 ⟨Ne.symm e2, hB⟩) ha hb
    · intro m hm
      by_cases e : m = ℓ
      · exact ⟨ℓ, h2, e ▸ subset_rfl⟩
      · obtain ⟨B, hB, hs⟩ := b m (mem_erase.2 ⟨e, hm⟩)
        exact ⟨B, mem_of_mem_erase hB, hs⟩
    · rw [← insert_erase h1, ← insert_erase h2, biUnion_insert, biUnion_insert, c]
  · rintro ⟨a, b, c⟩
    refine ⟨a.erase _, fun m hm => ?_, ?_⟩
    · obtain ⟨hne, hm'⟩ := mem_erase.1 hm
      obtain ⟨B, hB, hs⟩ := b m hm'
      refine ⟨B, mem_erase.2 ⟨?_, hB⟩, hs⟩
      rintro rfl
      obtain ⟨i, hi⟩ := hL.nonempty hm'
      exact hne (hL.eq hm' h1 hi (hs hi))
    · ext i
      have hc : (∃ A ∈ π, i ∈ A) ↔ ∃ A ∈ L, i ∈ A := by rw [← mem_U, ← mem_U, c]
      rw [mem_U, mem_U]
      constructor
      · rintro ⟨A, hA, hi⟩
        obtain ⟨hne, hA'⟩ := mem_erase.1 hA
        obtain ⟨D, hD, hd⟩ := hc.1 ⟨A, hA', hi⟩
        refine ⟨D, mem_erase.2 ⟨?_, hD⟩, hd⟩
        rintro rfl
        exact hne (a.eq hA' h2 hi hd)
      · rintro ⟨A, hA, hi⟩
        obtain ⟨hne, hA'⟩ := mem_erase.1 hA
        obtain ⟨D, hD, hd⟩ := hc.2 ⟨A, hA', hi⟩
        refine ⟨D, mem_erase.2 ⟨?_, hD⟩, hd⟩
        rintro rfl
        exact hne (hL.eq hA' h1 hi hd)

/-- Only partitions into unions of lineages have positive probability. -/
lemma jump_support : ∀ k L π, Lin L → jump Λ θ k L π ≠ 0 → Coarse L π := by
  have base : Coarse ∅ ∅ := ⟨⟨by simp, by simp⟩, by simp, rfl⟩
  intro k
  induction k with
  | zero =>
    intro L π _ h
    rw [jump] at h
    split_ifs at h with h'
    · rw [h'.1, h'.2]; exact base
    · exact absurd rfl h
  | succ k ih =>
    intro L π hL h
    rw [jump] at h
    split_ifs at h with h1 h2
    · rw [h1, h2]; exact base
    · exact absurd rfl h
    · by_contra hc
      apply h
      rw [sum_eq_zero, sum_eq_zero, add_zero, zero_div]
      · intro T hT
        simp only [mem_filter, mem_powerset] at hT
        have hne : T.Nonempty := card_pos.1 (by omega)
        by_contra hn
        exact hc ((coarse_merge_iff hT.1).1 (ih _ _ (hL.merge hT.1 hne) (right_ne_zero_of_mul hn))).1
      · intro l hl
        simp only [mem_filter] at hl
        by_contra hn
        exact hc ((coarse_erase hL hl.1 hl.2).1 (ih _ _ (hL.erase l) (right_ne_zero_of_mul hn)))

end LCOAL
