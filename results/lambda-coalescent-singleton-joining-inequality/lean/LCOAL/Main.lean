import LCOAL.Part
import LCOAL.Consist
import LCOAL.Kingman
import LCOAL.Strict

/-! The full statement. -/

namespace LCOAL
open MeasureTheory Finset

theorem consistent : Consistent := by
  intro Λ _ θ hθ n π
  by_cases hπ : Part n π
  · have hsub : (insert ∅ π).image (glue n π) ⊆ (candidates (n + 1)).filter (restrict n · = π) := by
      intro σ hσ
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hσ
      exact mem_filter.2 ⟨part_candidates (glue_part hπ hB), glue_restrict hπ hB⟩
    rw [← sum_subset hsub, sum_image fun B hB C hC e => glue_inj hπ hB hC e]
    · rw [sum_insert hπ.1.1, law_glue hθ hπ (mem_insert_self _ _), erase_eq_of_notMem hπ.1.1, card_empty, zero_add,
        sum_congr rfl fun B hB => law_glue hθ hπ (mem_insert_of_mem hB), law_eq hθ hπ,
        ← AA_eq hθ _ (bs π) rfl (bs_zero hπ.1.1)]
      unfold AA
      congr 1
      change _ = (Multiset.map _ (Multiset.map card π.val)).sum
      rw [Multiset.map_map]
      refine sum_congr rfl fun B hB => ?_
      simp only [Function.comp]
      rw [bs_erase hB, Multiset.erase_cons_head]
    · intro σ hσ hn
      by_contra h
      obtain ⟨_, B, hB, e⟩ := exists_glue (law_part h)
      rw [(mem_filter.1 hσ).2] at hB e
      exact hn (mem_image.2 ⟨B, hB, e.symm⟩)
  · have h0 : law Λ θ n π = 0 := by
      by_contra h
      exact hπ (law_part h)
    rw [h0]
    refine sum_eq_zero fun σ hσ => ?_
    by_contra h
    have := (exists_glue (law_part h)).1
    rw [(mem_filter.1 hσ).2] at this
    exact hπ this

theorem isLaw : IsLaw := by
  intro Λ _ θ hθ n
  refine ⟨law_nonneg hθ n, ?_, fun π h => ?_⟩
  · induction n with
    | zero =>
      have e : (range 0).image (singleton : ℕ → Finset ℕ) = ∅ := rfl
      rw [sum_eq_single_of_mem ∅ (by simp [candidates])]
      · simp [law, jump]
      · intro π _ h
        simp [law, jump, h]
    | succ n ih =>
      rw [← ih, ← sum_fiberwise_of_maps_to (g := restrict n) (t := candidates n)]
      · exact sum_congr rfl fun π _ => consistent Λ θ hθ n π
      · intro σ hσ
        refine mem_powerset.2 fun A hA => mem_powerset.2 fun i hi => ?_
        obtain ⟨_, C, hC, rfl⟩ := mem_restrict.1 hA
        have h1 := mem_range.1 (mem_powerset.1 (mem_powerset.1 hσ hC) (mem_of_mem_erase hi))
        have h2 := ne_of_mem_erase hi
        exact mem_range.2 (by omega)
  · have := law_part h
    exact ⟨this.1.1, this.1.2, this.2⟩

lemma joinProb_eq {Λ : Measure unitInterval} {θ : ℝ} (hθ : 0 < θ) {n : ℕ} {π : Finset (Finset ℕ)} (hπ : Part n π)
    {B : Finset ℕ} (hB : B ∈ π) :
    joinProb Λ θ n π B = p Λ θ ((B.card + 1) ::ₘ bs (π.erase B)) / law Λ θ n π := by
  have hB' : B ∈ insert ∅ π := mem_insert_of_mem hB
  unfold joinProb
  rw [sum_eq_single_of_mem (glue n π B), law_glue hθ hπ hB']
  · exact mem_filter.2 ⟨part_candidates (glue_part hπ hB'), glue_restrict hπ hB', (glue_mem_iff hπ hB' hB').2 rfl⟩
  · intro σ hσ hne
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hσ
    by_contra h
    obtain ⟨_, C, hC, e⟩ := exists_glue (law_part h)
    rw [h1] at hC e
    rw [e] at h2
    exact hne (by rw [e, (glue_mem_iff hπ hC hB').1 h2])

/-- The two joining probabilities in terms of `DD`. -/
lemma join_diff {Λ : Measure unitInterval} {θ : ℝ} (hθ : 0 < θ) {n : ℕ} {π : Finset (Finset ℕ)} (hπ : Part n π)
    {B : Finset ℕ} (hB : B ∈ π) {j : ℕ} (hj : {j} ∈ π) (hne : {j} ≠ B) :
    joinProb Λ θ n π B - B.card * joinProb Λ θ n π {j} = DD Λ θ B.card (bs ((π.erase B).erase {j})) / law Λ θ n π
    ∧ law Λ θ n π = p Λ θ (B.card ::ₘ 1 ::ₘ bs ((π.erase B).erase {j})) := by
  have h1 : bs (π.erase B) = 1 ::ₘ bs ((π.erase B).erase {j}) := by
    rw [bs_erase (mem_erase.2 ⟨hne, hj⟩), card_singleton]
  have h2 : bs (π.erase {j}) = B.card ::ₘ bs ((π.erase B).erase {j}) := by
    rw [bs_erase (mem_erase.2 ⟨hne.symm, hB⟩), erase_right_comm]
  constructor
  · rw [joinProb_eq hθ hπ hB, joinProb_eq hθ hπ hj, h1, h2, card_singleton]
    unfold DD
    rw [Multiset.cons_swap (1 + 1) B.card]
    ring
  · rw [law_eq hθ hπ, bs_erase hB, h1]

theorem inequality : Inequality := by
  intro Λ _ _ θ hθ n _ π hp B hB j hj hne
  have hπ := law_part hp.ne'
  have h := (join_diff (Λ := Λ) hθ hπ hB hj hne).1
  have h1 : 1 ≤ B.card := card_pos.2 (hπ.1.nonempty hB)
  have := div_nonneg (DD_nonneg (Λ := Λ) hθ _ B.card (bs ((π.erase B).erase {j})) rfl h1) hp.le
  linarith

theorem equalityCase : EqualityCase := by
  intro Λ _ hΛ θ hθ n _ π hp B hB hB2 j hj hne
  have hπ := law_part hp.ne'
  obtain ⟨h, hl⟩ := join_diff (Λ := Λ) hθ hπ hB hj hne
  constructor
  · intro e
    by_contra hK
    have h0 : 0 ∉ bs ((π.erase B).erase {j}) :=
      bs_zero fun h => hπ.1.1 (mem_of_mem_erase (mem_of_mem_erase h))
    have := div_pos (DD_pos hθ hΛ hK hB2 h0 (hl ▸ hp)) hp
    linarith
  · rintro ⟨c, rfl⟩
    rw [DD_dirac hθ c (by omega), zero_div] at h
    linarith

/-- LCOAL, complete. -/
theorem lcoal_full : FullStatement := ⟨isLaw, consistent, inequality, equalityCase⟩

end LCOAL

#print axioms LCOAL.lcoal_full
