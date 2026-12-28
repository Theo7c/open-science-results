import LCOAL.Bridge2

/-! Partitions of the sample, and the ways to add one individual to them. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} {θ : ℝ}

def Part (n : ℕ) (π : Finset (Finset ℕ)) : Prop := Lin π ∧ π.biUnion id = range n

/-- The lineages at the start. -/
def start (n : ℕ) : Finset (Finset ℕ) := (range n).image singleton

lemma start_lin (n : ℕ) : Lin (start n) := by
  refine Lin.of_eq ?_ ?_
  · intro h
    obtain ⟨i, _, hi⟩ := mem_image.1 h
    exact singleton_ne_empty i hi
  · intro A hA B hB i ha hb
    obtain ⟨a, _, rfl⟩ := mem_image.1 hA
    obtain ⟨b, _, rfl⟩ := mem_image.1 hB
    rw [← mem_singleton.1 ha, ← mem_singleton.1 hb]

lemma start_U (n : ℕ) : (start n).biUnion id = range n := by
  ext i; rw [mem_U]
  constructor
  · rintro ⟨A, hA, hi⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hA
    exact mem_singleton.1 hi ▸ ha
  · intro hi; exact ⟨{i}, mem_image_of_mem _ hi, mem_singleton_self i⟩

lemma start_card (n : ℕ) : (start n).card = n := by
  unfold start; rw [card_image_of_injective _ singleton_injective, card_range]

lemma coarse_start {n : ℕ} {π : Finset (Finset ℕ)} : Coarse (start n) π ↔ Part n π := by
  unfold Coarse Part
  rw [start_U]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun ℓ hl => ?_, h.2⟩⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
  rw [← h.2] at ha
  obtain ⟨B, hB, hb⟩ := mem_U.1 ha
  exact ⟨B, hB, singleton_subset_iff.2 hb⟩

lemma Part.sub {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B : Finset ℕ} (hB : B ∈ π) : B ⊆ range n := by
  rw [← h.2]; exact fun i hi => mem_U.2 ⟨B, hB, hi⟩

lemma cnt_start {n : ℕ} {B : Finset ℕ} (hB : B ⊆ range n) : cnt (start n) B = B.card := by
  have : (start n).filter (· ⊆ B) = B.image singleton := by
    ext A
    simp only [start, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, _, rfl⟩, hs⟩; exact ⟨a, singleton_subset_iff.1 hs, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hB ha, rfl⟩, singleton_subset_iff.2 ha⟩
  unfold cnt; rw [this, card_image_of_injective _ singleton_injective]

/-- Block sizes of a partition. -/
def bs (π : Finset (Finset ℕ)) : Multiset ℕ := π.val.map card

lemma law_eq (hθ : 0 < θ) {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) : law Λ θ n π = p Λ θ (bs π) := by
  change jump Λ θ n (start n) π = _
  rw [jump_eq hθ n _ _ (start_card n).le (start_lin n) (coarse_start.2 h)]
  congr 1
  exact Multiset.map_congr rfl fun B hB => cnt_start (h.sub hB)

lemma law_part {n : ℕ} {π : Finset (Finset ℕ)} (h : law Λ θ n π ≠ 0) : Part n π :=
  coarse_start.1 (jump_support n (start n) π (start_lin n) h)

lemma law_nonneg (hθ : 0 < θ) (n : ℕ) (π : Finset (Finset ℕ)) : 0 ≤ law Λ θ n π := by
  by_cases h : Part n π
  · rw [law_eq hθ h]; exact p_nonneg hθ _
  · by_contra hn
    exact h (law_part (Λ := Λ) (θ := θ) fun h0 => hn h0.ge)

lemma bs_cons {π : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∉ π) : bs (insert B π) = B.card ::ₘ bs π := by
  unfold bs; rw [insert_val_of_notMem hB, Multiset.map_cons]

lemma bs_erase {π : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∈ π) : bs π = B.card ::ₘ bs (π.erase B) := by
  rw [← bs_cons (notMem_erase B π), insert_erase hB]

lemma bs_zero {π : Finset (Finset ℕ)} (h : ∅ ∉ π) : 0 ∉ bs π := by
  intro h0
  obtain ⟨B, hB, hc⟩ := Multiset.mem_map.1 h0
  exact h (card_eq_zero.1 hc ▸ hB)

lemma bs_sum {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) : (bs π).sum = n := by
  have := sizes_sum (start_lin n) (coarse_start.2 h)
  rw [start_card] at this
  rw [← this]
  congr 1
  exact Multiset.map_congr rfl fun B hB => (cnt_start (h.sub hB)).symm

/-- Put individual `n` in the class `B`; `B = ∅` makes a new class. -/
def glue (n : ℕ) (π : Finset (Finset ℕ)) (B : Finset ℕ) : Finset (Finset ℕ) := insert (insert n B) (π.erase B)

lemma Part.n_notMem {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B : Finset ℕ} (hB : B ∈ insert ∅ π) : n ∉ B := by
  rcases mem_insert.1 hB with rfl | hB
  · exact notMem_empty n
  · intro hn; exact absurd (mem_range.1 (h.sub hB hn)) (lt_irrefl n)

lemma glue_notMem {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) (B : Finset ℕ) : insert n B ∉ π.erase B :=
  fun hm => h.n_notMem (mem_insert_of_mem (mem_of_mem_erase hm)) (mem_insert_self n B)

lemma glue_part {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B : Finset ℕ} (hB : B ∈ insert ∅ π) :
    Part (n + 1) (glue n π B) := by
  have aux : ∀ C ∈ π.erase B, ∀ i, i ∈ insert n B → i ∈ C → False := by
    intro C hC i hi hc
    obtain ⟨hne, hC'⟩ := mem_erase.1 hC
    rcases mem_insert.1 hi with rfl | hi
    · exact h.n_notMem (mem_insert_of_mem hC') hc
    · rcases mem_insert.1 hB with rfl | hB
      · exact notMem_empty i hi
      · exact hne (h.1.eq hC' hB hc hi)
  refine ⟨Lin.of_eq ?_ ?_, ?_⟩
  · intro h0
    rcases mem_insert.1 h0 with e | h0
    · exact insert_ne_empty n B e.symm
    · exact h.1.1 (mem_of_mem_erase h0)
  · intro A hA C hC i ha hc
    rcases mem_insert.1 hA with rfl | hA <;> rcases mem_insert.1 hC with rfl | hC
    · rfl
    · exact (aux C hC i ha hc).elim
    · exact (aux A hA i hc ha).elim
    · exact h.1.eq (mem_of_mem_erase hA) (mem_of_mem_erase hC) ha hc
  · ext i
    rw [mem_U, range_add_one, mem_insert, ← h.2, mem_U]
    constructor
    · rintro ⟨A, hA, hi⟩
      rcases mem_insert.1 hA with rfl | hA
      · rcases mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · rcases mem_insert.1 hB with rfl | hB
          · exact absurd hi (notMem_empty i)
          · exact Or.inr ⟨B, hB, hi⟩
      · exact Or.inr ⟨A, mem_of_mem_erase hA, hi⟩
    · rintro (rfl | ⟨A, hA, hi⟩)
      · exact ⟨_, mem_insert_self _ _, mem_insert_self _ _⟩
      · by_cases e : A = B
        · exact ⟨_, mem_insert_self _ _, mem_insert_of_mem (e ▸ hi)⟩
        · exact ⟨A, mem_insert_of_mem (mem_erase.2 ⟨e, hA⟩), hi⟩

lemma mem_restrict {n : ℕ} {σ : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ restrict n σ ↔ A ≠ ∅ ∧ ∃ C ∈ σ, C.erase n = A := by
  unfold restrict; rw [mem_erase, mem_image]

lemma glue_restrict {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B : Finset ℕ} (hB : B ∈ insert ∅ π) :
    restrict n (glue n π B) = π := by
  ext A
  rw [mem_restrict]
  constructor
  · rintro ⟨hne, C, hC, rfl⟩
    rcases mem_insert.1 hC with rfl | hC
    · rw [erase_insert (h.n_notMem hB)] at hne ⊢
      exact (mem_insert.1 hB).resolve_left hne
    · have hC := mem_of_mem_erase hC
      rwa [erase_eq_of_notMem (h.n_notMem (mem_insert_of_mem hC))]
  · intro hA
    refine ⟨fun e => h.1.1 (e ▸ hA), ?_⟩
    by_cases e : A = B
    · exact ⟨_, mem_insert_self _ _, by rw [erase_insert (h.n_notMem hB), e]⟩
    · exact ⟨A, mem_insert_of_mem (mem_erase.2 ⟨e, hA⟩), erase_eq_of_notMem (h.n_notMem (mem_insert_of_mem hA))⟩

/-- Every partition of the larger sample arises by gluing `n` to its restriction. -/
lemma exists_glue {n : ℕ} {σ : Finset (Finset ℕ)} (h : Part (n + 1) σ) :
    Part n (restrict n σ) ∧ ∃ B ∈ insert ∅ (restrict n σ), σ = glue n (restrict n σ) B := by
  have hR : Part n (restrict n σ) := by
    refine ⟨Lin.of_eq (fun h0 => (mem_restrict.1 h0).1 rfl) ?_, ?_⟩
    · intro A hA B hB i ha hb
      obtain ⟨_, C, hC, rfl⟩ := mem_restrict.1 hA
      obtain ⟨_, D, hD, rfl⟩ := mem_restrict.1 hB
      rw [h.1.eq hC hD (mem_of_mem_erase ha) (mem_of_mem_erase hb)]
    · ext i
      have hi : (∃ A ∈ σ, i ∈ A) ↔ i < n + 1 := by rw [← mem_U, h.2, mem_range]
      rw [mem_U, mem_range]
      constructor
      · rintro ⟨A, hA, ha⟩
        obtain ⟨_, C, hC, rfl⟩ := mem_restrict.1 hA
        obtain ⟨hne, hc⟩ := mem_erase.1 ha
        have := hi.1 ⟨C, hC, hc⟩
        omega
      · intro hin
        obtain ⟨C, hC, hc⟩ := hi.2 (by omega)
        have : i ∈ C.erase n := mem_erase.2 ⟨by omega, hc⟩
        exact ⟨C.erase n, mem_restrict.2 ⟨ne_empty_of_mem this, C, hC, rfl⟩, this⟩
  refine ⟨hR, ?_⟩
  have hn : n ∈ σ.biUnion id := by rw [h.2]; exact mem_range.2 (by omega)
  obtain ⟨C, hC, hnC⟩ := mem_U.1 hn
  have other : ∀ A ∈ σ, A ≠ C → A.erase n = A := fun A hA hne =>
    erase_eq_of_notMem fun hnA => hne (h.1.eq hA hC hnA hnC)
  refine ⟨C.erase n, ?_, ?_⟩
  · by_cases e : C.erase n = ∅
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_restrict.2 ⟨e, C, hC, rfl⟩)
  · unfold glue
    rw [insert_erase hnC]
    ext A
    rw [mem_insert, mem_erase, mem_restrict]
    constructor
    · intro hA
      by_cases e : A = C
      · exact Or.inl e
      · refine Or.inr ⟨?_, ?_, A, hA, other A hA e⟩
        · intro e2
          obtain ⟨i, hi⟩ := h.1.nonempty hA
          exact e (h.1.eq hA hC hi (mem_of_mem_erase (e2 ▸ hi)))
        · exact (h.1.nonempty hA).ne_empty
    · rintro (rfl | ⟨h1, _, D, hD, rfl⟩)
      · exact hC
      · have : D ≠ C := fun e => h1 (e ▸ rfl)
        rwa [other D hD this]

lemma glue_mem_iff {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B C : Finset ℕ} (hB : B ∈ insert ∅ π)
    (hC : C ∈ insert ∅ π) : insert n C ∈ glue n π B ↔ C = B := by
  constructor
  · intro hm
    rcases mem_insert.1 hm with e | hm
    · rw [← erase_insert (h.n_notMem hC), e, erase_insert (h.n_notMem hB)]
    · exact absurd (mem_insert_self n C) (h.n_notMem (mem_insert_of_mem (mem_of_mem_erase hm)))
  · rintro rfl; exact mem_insert_self _ _

lemma glue_inj {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B C : Finset ℕ} (hB : B ∈ insert ∅ π)
    (hC : C ∈ insert ∅ π) (e : glue n π B = glue n π C) : B = C :=
  (glue_mem_iff h hC hB).1 (e ▸ mem_insert_self _ _)

lemma part_candidates {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) : π ∈ candidates n :=
  mem_powerset.2 fun _ hB => mem_powerset.2 (h.sub hB)

lemma law_glue (hθ : 0 < θ) {n : ℕ} {π : Finset (Finset ℕ)} (h : Part n π) {B : Finset ℕ} (hB : B ∈ insert ∅ π) :
    law Λ θ (n + 1) (glue n π B) = p Λ θ ((B.card + 1) ::ₘ bs (π.erase B)) := by
  rw [law_eq hθ (glue_part h hB)]
  unfold glue
  rw [bs_cons (glue_notMem h B), card_insert_of_notMem (h.n_notMem hB)]

end LCOAL
