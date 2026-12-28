import LCOAL.Eppf

/-! Consistency of the block-size function: adding one individual and forgetting it changes nothing. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} {θ : ℝ}

lemma swap_erase (s : Multiset ℕ) (G : ℕ → ℕ → ℝ) :
    (s.map fun x => ((s.erase x).map fun y => G x y).sum).sum
      = (s.map fun x => ((s.erase x).map fun y => G y x).sum).sum := by
  have e : ∀ H : ℕ → ℕ → ℝ, (s.map fun x => ((s.erase x).map fun y => H x y).sum).sum
      = (s.map fun x => (s.map fun y => H x y).sum).sum - (s.map fun x => H x x).sum := by
    intro H
    rw [← Multiset.sum_map_sub]
    congr 1
    refine Multiset.map_congr rfl fun x hx => ?_
    have := Multiset.sum_map_erase (f := fun y => H x y) hx
    linarith
  rw [e, e, Multiset.sum_map_sum_map]

lemma mv_msum (x : ℕ) (r : ℕ → ℝ) (g : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (w : Multiset ℕ) :
    (w.map fun y => (if x = 1 then θ / 2 * g y else 0) + ∑ m ∈ Icc 2 x, r m * h m y).sum
      = (if x = 1 then θ / 2 * (w.map g).sum else 0) + ∑ m ∈ Icc 2 x, r m * (w.map (h m)).sum := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, sum_add_distrib]
    split_ifs <;> ring

/-- Sum over all ways to add one individual. -/
noncomputable def AA (Λ : Measure unitInterval) (θ : ℝ) (s : Multiset ℕ) : ℝ :=
  p Λ θ (1 ::ₘ s) + (s.map fun y => p Λ θ ((y + 1) ::ₘ s.erase y)).sum

lemma AA_cons (z : ℕ) (t : Multiset ℕ) : AA Λ θ (z ::ₘ t)
    = p Λ θ (1 ::ₘ z ::ₘ t) + p Λ θ ((z + 1) ::ₘ t)
      + (t.map fun y => p Λ θ ((y + 1) ::ₘ z ::ₘ t.erase y)).sum := by
  unfold AA
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, ← add_assoc]
  congr 2
  refine Multiset.map_congr rfl fun y hy => ?_
  rw [Multiset.erase_cons_tail_of_mem hy]

lemma AA_block [IsFiniteMeasure Λ] {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) (t : Multiset ℕ)
    (h1 : x = 1 → AA Λ θ t = p Λ θ t)
    (h2 : ∀ m, 2 ≤ m → m ≤ x → AA Λ θ ((x - m + 1) ::ₘ t) = p Λ θ ((x - m + 1) ::ₘ t)) :
    mv Λ θ (fun u => p Λ θ (1 ::ₘ u)) (n + 1) x t + mv Λ θ (p Λ θ) (n + 1) (x + 1) t
      + (t.map fun y => mv Λ θ (fun u => p Λ θ ((y + 1) ::ₘ u)) (n + 1) x (t.erase y)).sum
    = x * rate Λ (n + 1) 2 * p Λ θ (x ::ₘ t) + mv Λ θ (p Λ θ) n x t := by
  rw [mv_big _ _ (by omega : x + 1 ≠ 1), pascal_sum (rate Λ (n + 1)) (fun i => p Λ θ (i ::ₘ t)) x]
  unfold mv
  rw [mv_msum x (fun m => rate Λ (n + 1) m * (x.choose m : ℝ)) (fun y => p Λ θ ((y + 1) ::ₘ t.erase y))
    (fun m y => p Λ θ ((y + 1) ::ₘ (x - m + 1) ::ₘ t.erase y))]
  have hs : ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * p Λ θ ((x - m + 1) ::ₘ t)
      = ∑ m ∈ Icc 2 x, rate Λ (n + 1) m * (x.choose m : ℝ) * p Λ θ (1 ::ₘ (x - m + 1) ::ₘ t)
        + ∑ m ∈ Icc 2 x, rate Λ (n + 1) m * (x.choose m : ℝ) * p Λ θ ((x - m + 1 + 1) ::ₘ t)
        + ∑ m ∈ Icc 2 x, rate Λ (n + 1) m * (x.choose m : ℝ)
            * (t.map fun y => p Λ θ ((y + 1) ::ₘ (x - m + 1) ::ₘ t.erase y)).sum
        + ∑ m ∈ Icc 2 x, rate Λ (n + 1) (m + 1) * (x.choose m : ℝ) * p Λ θ ((x - m + 1) ::ₘ t) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm2, hmx⟩ := mem_Icc.1 hm
    have := h2 m hm2 hmx
    rw [AA_cons] at this
    rw [rate_split hm2 (hmx.trans hxn)]
    linear_combination (-(rate Λ (n + 1) m * (x.choose m : ℝ))) * this
  rw [hs]
  split_ifs with h
  · have := h1 h
    unfold AA at this
    linear_combination θ / 2 * this
  · ring

theorem AA_eq [IsFiniteMeasure Λ] (hθ : 0 < θ) : ∀ N (s : Multiset ℕ), s.sum = N → 0 ∉ s → AA Λ θ s = p Λ θ s := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hN h0
    rcases eq_or_ne s 0 with rfl | hs
    · unfold AA
      have := p_one (Λ := Λ) hθ
      rw [p_zero]; simpa using this
    have hb : ∀ x ∈ s, mv Λ θ (fun u => p Λ θ (1 ::ₘ u)) (N + 1) x (s.erase x)
          + mv Λ θ (p Λ θ) (N + 1) (x + 1) (s.erase x)
          + ((s.erase x).map fun y => mv Λ θ (fun u => p Λ θ ((y + 1) ::ₘ u)) (N + 1) x ((s.erase x).erase y)).sum
        = x * (rate Λ (N + 1) 2 * p Λ θ s) + mv Λ θ (p Λ θ) N x (s.erase x) := by
      intro x hx
      have hsx := Multiset.sum_erase hx
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun h => h0 (h ▸ hx)
      have h0' : 0 ∉ s.erase x := fun h => h0 (Multiset.mem_of_mem_erase h)
      rw [AA_block hx1 (by omega) _ (fun h => ih _ (by omega) _ rfl h0') (fun m h2 hm => ?_),
        Multiset.cons_erase hx, mul_assoc]
      refine ih _ ?_ _ rfl ?_
      · rw [Multiset.sum_cons]; omega
      · rw [Multiset.mem_cons]; rintro (h | h)
        · omega
        · exact h0' h
    have hb' := congrArg Multiset.sum (Multiset.map_congr (rfl : s = s) hb)
    have hcast : (s.map (Nat.cast : ℕ → ℝ)).sum = N := by
      rw [← hN]; exact (Nat.cast_multiset_sum (R := ℝ) s).symm
    simp only [Multiset.sum_map_add] at hb'
    rw [Multiset.sum_map_mul_right, hcast, ← p_rec hθ hs hN] at hb'
    have r1 := p_rec1 (Λ := Λ) hθ 1 s (n := N + 1) (by omega)
    rw [mv_one] at r1
    have r2 : totalRate Λ θ (N + 1) * (s.map fun y => p Λ θ ((y + 1) ::ₘ s.erase y)).sum
        = (s.map fun x => mv Λ θ (p Λ θ) (N + 1) (x + 1) (s.erase x)).sum
          + (s.map fun x => ((s.erase x).map fun y =>
              mv Λ θ (fun u => p Λ θ ((x + 1) ::ₘ u)) (N + 1) y ((s.erase x).erase y)).sum).sum := by
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      have hsx := Multiset.sum_erase hx
      exact p_rec1 hθ (x + 1) _ (by omega)
    rw [swap_erase s fun x y => mv Λ θ (fun u => p Λ θ ((x + 1) ::ₘ u)) (N + 1) y ((s.erase x).erase y)] at r2
    simp only [Multiset.erase_comm s _ _] at r2 hb'
    have hpos := totalRate_pos (Λ := Λ) hθ (Nat.succ_ne_zero N)
    refine mul_left_cancel₀ hpos.ne' ?_
    have ht := totalRate_succ (Λ := Λ) (θ := θ) N
    unfold AA
    simp only [Nat.succ_eq_add_one] at *
    rw [mul_add, r1, r2]
    rw [ht]
    linear_combination hb'

end LCOAL
