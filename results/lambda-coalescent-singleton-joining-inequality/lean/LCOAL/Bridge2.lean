import LCOAL.Bridge

/-! Main step: `jump` equals the block-size function. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} {θ : ℝ}

/-- Numbers of lineages in the classes. -/
def sizes (L π : Finset (Finset ℕ)) : Multiset ℕ := π.val.map (cnt L)

lemma sizes_cons {L π : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∈ π) :
    sizes L π = cnt L B ::ₘ sizes L (π.erase B) := by
  unfold sizes
  rw [← Multiset.map_cons, ← insert_val_of_notMem (notMem_erase B π), insert_erase hB]

lemma sizes_erase {L π : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∈ π) :
    (sizes L π).erase (cnt L B) = sizes L (π.erase B) := by
  rw [sizes_cons hB, Multiset.erase_cons_head]

lemma sizes_congr {L L' π : Finset (Finset ℕ)} (h : ∀ B ∈ π, cnt L B = cnt L' B) : sizes L π = sizes L' π :=
  Multiset.map_congr rfl h

lemma sizes_sum {L π : Finset (Finset ℕ)} (hL : Lin L) (h : Coarse L π) : (sizes L π).sum = L.card := by
  have e : L = π.biUnion fun B => L.filter (· ⊆ B) := by
    ext ℓ
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun hl => by obtain ⟨B, hB, hs⟩ := h.2.1 ℓ hl; exact ⟨B, hB, hl, hs⟩, fun ⟨_, _, hl, _⟩ => hl⟩
  have c : (π.biUnion fun B => L.filter (· ⊆ B)).card = ∑ B ∈ π, cnt L B := by
    refine card_biUnion fun A hA B hB hne => Finset.disjoint_left.2 fun ℓ h1 h2 => hne ?_
    obtain ⟨hl, h1⟩ := mem_filter.1 h1
    obtain ⟨i, hi⟩ := hL.nonempty hl
    exact h.1.eq hA hB (h1 hi) ((mem_filter.1 h2).2 hi)
  rw [← e] at c
  exact c.symm

lemma cnt_one {L π : Finset (Finset ℕ)} (hL : Lin L) (h : Coarse L π) {B : Finset ℕ} (hB : B ∈ π) :
    cnt L B = 1 ↔ B ∈ L := by
  constructor
  · intro h1
    obtain ⟨ℓ, hl⟩ := card_eq_one.1 h1
    have hm : ℓ ∈ L.filter (· ⊆ B) := by rw [hl]; exact mem_singleton_self _
    obtain ⟨hlL, hs⟩ := mem_filter.1 hm
    have : ℓ = B := by
      refine subset_antisymm hs fun i hi => ?_
      have hU : i ∈ π.biUnion id := mem_U.2 ⟨B, hB, hi⟩
      rw [h.2.2] at hU
      obtain ⟨A, hA, ha⟩ := mem_U.1 hU
      obtain ⟨C, hC, hAC⟩ := h.2.1 A hA
      have hCB : C = B := h.1.eq hC hB (hAC ha) hi
      have : A ∈ L.filter (· ⊆ B) := mem_filter.2 ⟨hA, hCB ▸ hAC⟩
      rw [hl, mem_singleton] at this
      exact this ▸ ha
    exact this ▸ hlL
  · intro hBL
    unfold cnt
    rw [card_eq_one]
    refine ⟨B, ?_⟩
    ext A
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hA, hs⟩
      obtain ⟨i, hi⟩ := hL.nonempty hA
      exact hL.eq hA hBL hi (hs hi)
    · rintro rfl; exact ⟨hBL, subset_rfl⟩

lemma cnt_pos {L π : Finset (Finset ℕ)} (h : Coarse L π) {B : Finset ℕ} (hB : B ∈ π) : cnt L B ≠ 0 := by
  obtain ⟨i, hi⟩ := h.1.nonempty hB
  have hU : i ∈ π.biUnion id := mem_U.2 ⟨B, hB, hi⟩
  rw [h.2.2] at hU
  obtain ⟨A, hA, ha⟩ := mem_U.1 hU
  obtain ⟨C, hC, hAC⟩ := h.2.1 A hA
  have hCB : C = B := h.1.eq hC hB (hAC ha) hi
  exact (card_pos.2 ⟨A, mem_filter.2 ⟨hA, hCB ▸ hAC⟩⟩).ne'

lemma sizes_mut {L π : Finset (Finset ℕ)} (hL : Lin L) (h : Coarse L π) {ℓ : Finset ℕ} (h1 : ℓ ∈ L) (h2 : ℓ ∈ π) :
    sizes (L.erase ℓ) (π.erase ℓ) = sizes L (π.erase ℓ) := by
  refine sizes_congr fun B hB => ?_
  obtain ⟨hne, hB'⟩ := mem_erase.1 hB
  unfold cnt
  congr 1
  ext A
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hA⟩, hs⟩; exact ⟨hA, hs⟩
  · rintro ⟨hA, hs⟩
    refine ⟨⟨?_, hA⟩, hs⟩
    rintro rfl
    obtain ⟨i, hi⟩ := hL.nonempty hA
    exact hne (h.1.eq hB' h2 (hs hi) hi)

lemma sizes_merge {L T π : Finset (Finset ℕ)} (hL : Lin L) (h : Coarse L π) (hT : T ⊆ L) (hne : T.Nonempty)
    {B : Finset ℕ} (hB : B ∈ π) (hs : ∀ ℓ ∈ T, ℓ ⊆ B) :
    sizes (merge L T) π = (cnt L B - T.card + 1) ::ₘ sizes L (π.erase B) := by
  have hUB : T.biUnion id ⊆ B := fun i hi => by obtain ⟨A, hA, ha⟩ := mem_U.1 hi; exact hs A hA ha
  rw [sizes_cons hB]
  congr 1
  · unfold cnt merge
    rw [filter_insert, ite_eq_left hUB, card_insert_of_notMem fun hm => U_notMem hL hT hne (mem_filter.1 hm).1]
    have e : (L \ T).filter (· ⊆ B) = L.filter (· ⊆ B) \ T := by
      ext A; simp only [mem_filter, mem_sdiff]; tauto
    rw [e, card_sdiff_of_subset fun A hA => mem_filter.2 ⟨hT hA, hs A hA⟩]
  · refine sizes_congr fun C hC => ?_
    obtain ⟨hCB, hC'⟩ := mem_erase.1 hC
    have dis : ∀ A : Finset ℕ, A.Nonempty → A ⊆ B → ¬ A ⊆ C := by
      rintro A ⟨i, hi⟩ h1 h2
      exact hCB (h.1.eq hC' hB (h2 hi) (h1 hi))
    have hUne : (T.biUnion id).Nonempty := by
      obtain ⟨A, hA⟩ := hne
      obtain ⟨i, hi⟩ := hL.nonempty (hT hA)
      exact ⟨i, mem_U.2 ⟨A, hA, hi⟩⟩
    unfold cnt merge
    rw [filter_insert, ite_eq_right (dis _ hUne hUB)]
    congr 1
    ext A
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨hA, _⟩, h2⟩; exact ⟨hA, h2⟩
    · rintro ⟨hA, h2⟩
      exact ⟨⟨hA, fun hAT => dis A (hL.nonempty hA) (hs A hAT) h2⟩, h2⟩

lemma sum_card_choose (S : Finset (Finset ℕ)) (F : ℕ → ℝ) :
    ∑ T ∈ S.powerset with 2 ≤ T.card, F T.card = ∑ m ∈ Icc 2 S.card, (S.card.choose m : ℝ) * F m := by
  rw [sum_filter, sum_powerset_apply_card (fun m => if 2 ≤ m then F m else 0)]
  have : Icc 2 S.card = (range (S.card + 1)).filter (2 ≤ ·) := by
    ext m; simp only [mem_Icc, mem_filter, mem_range]; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem jump_eq (hθ : 0 < θ) : ∀ k L π, L.card ≤ k → Lin L → Coarse L π →
    jump Λ θ k L π = p Λ θ (sizes L π) := by
  have base : ∀ π, Coarse ∅ π → π = ∅ := by
    intro π h
    rw [eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨i, hi⟩ := h.1.nonempty hB
    have : i ∈ π.biUnion id := mem_U.2 ⟨B, hB, hi⟩
    rw [h.2.2] at this
    simp at this
  intro k
  induction k with
  | zero =>
    intro L π hk _ hC
    have hL0 : L = ∅ := card_eq_zero.1 (by omega)
    subst hL0
    rw [base π hC, jump]
    simp [sizes, p_zero]
  | succ k ih =>
    intro L π hk hL hC
    rcases eq_or_ne L ∅ with hL0 | hL0
    · subst hL0
      rw [base π hC, jump]
      simp [sizes, p_zero]
    rw [jump, ite_eq_right hL0]
    have hcard : L.card ≠ 0 := fun h => hL0 (card_eq_zero.1 h)
    have hsum := sizes_sum hL hC
    have hs0 : sizes L π ≠ 0 := fun h => by rw [h] at hsum; simp at hsum; omega
    rw [div_eq_iff (totalRate_pos (Λ := Λ) hθ hcard).ne', mul_comm, p_rec hθ hs0 hsum]
    have e1 : ∑ ℓ ∈ L with ℓ ∈ π, θ / 2 * jump Λ θ k (L.erase ℓ) (π.erase ℓ)
        = ∑ B ∈ π, if cnt L B = 1 then θ / 2 * p Λ θ (sizes L (π.erase B)) else 0 := by
      rw [← sum_filter]
      have : L.filter (· ∈ π) = π.filter (cnt L · = 1) := by
        ext B; simp only [mem_filter]
        exact ⟨fun h => ⟨h.2, (cnt_one hL hC h.2).2 h.1⟩, fun h => ⟨(cnt_one hL hC h.1).1 h.2, h.1⟩⟩
      rw [← this]
      refine sum_congr rfl fun ℓ hl => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hl
      have := card_erase_of_mem h1
      rw [ih _ _ (by omega) (hL.erase ℓ) ((coarse_erase hL h1 h2).2 hC), sizes_mut hL hC h1 h2]
    have e2 : ∑ T ∈ L.powerset with 2 ≤ T.card, rate Λ L.card T.card * jump Λ θ k (insert (T.biUnion id) (L \ T)) π
        = ∑ B ∈ π, ∑ m ∈ Icc 2 (cnt L B), rate Λ L.card m * ((cnt L B).choose m : ℝ)
            * p Λ θ ((cnt L B - m + 1) ::ₘ sizes L (π.erase B)) := by
      have inner : ∀ B ∈ π, ∑ m ∈ Icc 2 (cnt L B), rate Λ L.card m * ((cnt L B).choose m : ℝ)
            * p Λ θ ((cnt L B - m + 1) ::ₘ sizes L (π.erase B))
          = ∑ T ∈ L.powerset with 2 ≤ T.card,
              if ∀ ℓ ∈ T, ℓ ⊆ B then rate Λ L.card T.card * jump Λ θ k (merge L T) π else 0 := by
        intro B hB
        have h1 := sum_card_choose (L.filter (· ⊆ B)) fun m => rate Λ L.card m
          * p Λ θ ((cnt L B - m + 1) ::ₘ sizes L (π.erase B))
        change _ = ∑ m ∈ Icc 2 (cnt L B), ((cnt L B).choose m : ℝ) * _ at h1
        rw [sum_congr rfl fun m _ => show rate Λ L.card m * ((cnt L B).choose m : ℝ)
            * p Λ θ ((cnt L B - m + 1) ::ₘ sizes L (π.erase B)) = ((cnt L B).choose m : ℝ) * (rate Λ L.card m
            * p Λ θ ((cnt L B - m + 1) ::ₘ sizes L (π.erase B))) by ring, ← h1, ← sum_filter]
        have hf : (L.filter (· ⊆ B)).powerset.filter (fun T => 2 ≤ T.card)
            = (L.powerset.filter (fun T => 2 ≤ T.card)).filter (fun T => ∀ ℓ ∈ T, ℓ ⊆ B) := by
          ext T
          simp only [mem_filter, mem_powerset]
          constructor
          · rintro ⟨h, h2⟩
            exact ⟨⟨fun A hA => (mem_filter.1 (h hA)).1, h2⟩, fun A hA => (mem_filter.1 (h hA)).2⟩
          · rintro ⟨⟨h, h2⟩, h3⟩
            exact ⟨fun A hA => mem_filter.2 ⟨h hA, h3 A hA⟩, h2⟩
        rw [hf]
        refine sum_congr rfl fun T hT => ?_
        simp only [mem_filter, mem_powerset] at hT
        obtain ⟨⟨hTL, hT2⟩, hs⟩ := hT
        have hne : T.Nonempty := card_pos.1 (by omega)
        have := merge_card hL hTL hne
        rw [ih _ _ (by omega) (hL.merge hTL hne) ((coarse_merge_iff hTL).2 ⟨hC, B, hB, hs⟩),
          sizes_merge hL hC hTL hne hB hs]
      rw [sum_congr rfl inner, sum_comm]
      refine sum_congr rfl fun T hT => ?_
      simp only [mem_filter, mem_powerset] at hT
      obtain ⟨hTL, hT2⟩ := hT
      have hne : T.Nonempty := card_pos.1 (by omega)
      by_cases hj : ∃ B ∈ π, ∀ ℓ ∈ T, ℓ ⊆ B
      · obtain ⟨B, hB, hs⟩ := hj
        rw [sum_eq_single_of_mem B hB, ite_eq_left hs]
        · rfl
        · intro C hCπ hCB
          refine ite_eq_right fun hs' => hCB ?_
          obtain ⟨A, hA⟩ := hne
          obtain ⟨i, hi⟩ := hL.nonempty (hTL hA)
          exact hC.1.eq hCπ hB (hs' A hA hi) (hs A hA hi)
      · rw [sum_eq_zero fun B hB => ite_eq_right fun hs => hj ⟨B, hB, hs⟩]
        have : jump Λ θ k (merge L T) π = 0 := by
          by_contra hn
          exact hj ((coarse_merge_iff hTL).1 (jump_support _ _ _ (hL.merge hTL hne) hn)).2
        change rate Λ L.card T.card * jump Λ θ k (merge L T) π = 0
        rw [this, mul_zero]
    rw [e1, e2, ← sum_add_distrib]
    change _ = (Multiset.map _ (Multiset.map (cnt L) π.val)).sum
    rw [Multiset.map_map]
    refine sum_congr rfl fun B hB => ?_
    simp only [Function.comp, sizes_erase hB, mv]

end LCOAL
