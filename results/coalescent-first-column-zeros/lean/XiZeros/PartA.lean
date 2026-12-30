/- Claim (A): `a₁, …, a₄ ≠ 0` for every `Ξ ∈ 𝒳`; hence the conjecture for `n = 3, 4, 5`. -/
import XiZeros.Paintbox

namespace XiZeros
open Finset

/-- The least-index representative: replaces `f` by a self-map of `Fin n` with the same kernel. -/
lemma exists_kernel {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) :
    ∃ g : Fin n → Fin n, (∀ s t, g s = g t ↔ f s = f t) ∧
      (univ.image g).card = (univ.image f).card := by
  have hex : ∀ s, ∃ r, f r = f s := fun s => ⟨s, rfl⟩
  choose g hg using fun s => (⟨Classical.choose (hex s), Classical.choose_spec (hex s)⟩ :
    ∃ r, f r = f s)
  let g' : Fin n → Fin n := fun s =>
    (univ.filter (fun r => f r = f s)).min' ⟨s, by simp⟩
  have hg' : ∀ s, f (g' s) = f s := by
    intro s
    have := min'_mem (univ.filter (fun r => f r = f s)) ⟨s, by simp⟩
    exact (mem_filter.1 this).2
  have hk : ∀ s t, g' s = g' t ↔ f s = f t := by
    intro s t
    constructor
    · intro h
      rw [← hg' s, h, hg' t]
    · intro h
      simp only [g', h]
  refine ⟨g', hk, ?_⟩
  have : (univ.image g').image f = univ.image f := by
    rw [image_image]
    exact image_congr fun s _ => hg' s
  conv_rhs => rw [← this]
  symm
  apply card_image_of_injOn
  intro y hy z hz e
  simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hy hz
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := hz
  rw [hk]
  rwa [hg', hg'] at e

/-- the event's rate does not depend on the chosen decision procedure -/
lemma Xi.ev_congr (Ξ : Xi) {b : ℕ} {E F : (Fin b → Option ℕ) → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ c, E c ↔ F c) : Ξ.ev b E = Ξ.ev b F :=
  MeasureTheory.lintegral_congr fun x => by rw [pbox_congr x h]

/- closes goals that differ only in the decision procedures used -/
local macro "same" : tactic => `(tactic| repeat' first
  | rfl
  | refine congrArg₂ (· + ·) ?_ ?_
  | congr 1)

set_option maxRecDepth 100000 in
lemma id32 : ∀ g : Fin 4 → Fin 4,
    (if (g 0 = g 1 ∧ g 0 ≠ g 2) then 1 else 0 : ℕ)
      = (if g 0 = g 1 ∧ (univ.image g).card + 1 = 4 then 1 else 0)
        + (if g 0 = g 1 ∧ g 0 = g 3 ∧ (univ.image g).card = 2 ∧ g 0 ≠ g 2 then 1 else 0)
        + (if g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2 then 1 else 0) := by decide

set_option maxRecDepth 100000 in
lemma id42 : ∀ g : Fin 4 → Fin 4,
    (if (univ.image g).card = 2 then 1 else 0 : ℕ)
      = (if g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 ≠ g 3 then 1 else 0)
        + (if g 0 = g 1 ∧ g 0 = g 3 ∧ g 0 ≠ g 2 then 1 else 0)
        + (if g 0 = g 2 ∧ g 0 = g 3 ∧ g 0 ≠ g 1 then 1 else 0)
        + (if g 1 = g 2 ∧ g 1 = g 3 ∧ g 1 ≠ g 0 then 1 else 0)
        + (if g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2 then 1 else 0)
        + (if g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1 then 1 else 0)
        + (if g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1 then 1 else 0) := by decide

/-- three blocks merge, the fourth stays -/
abbrev Tri (c : Fin 4 → Option ℕ) (s t u w : Fin 4) : Prop :=
  Coll c s t ∧ Coll c s u ∧ ¬ Coll c s w

/-- two simultaneous pair mergers -/
abbrev Dbl (c : Fin 4 → Option ℕ) (s t u w : Fin 4) : Prop :=
  Coll c s t ∧ Coll c u w ∧ ¬ Coll c s u

lemma Xi.ev_tri (Ξ : Xi) (σ : Equiv.Perm (Fin 4)) :
    Ξ.ev 4 (fun c => Tri c (σ 0) (σ 1) (σ 2) (σ 3)) = Ξ.ev 4 (fun c => Tri c 0 1 2 3) :=
  Ξ.ev_perm σ _ _ fun c => by simp only [Tri, coll_comp]

lemma Xi.ev_dbl (Ξ : Xi) (σ : Equiv.Perm (Fin 4)) :
    Ξ.ev 4 (fun c => Dbl c (σ 0) (σ 1) (σ 2) (σ 3)) = Ξ.ev 4 (fun c => Dbl c 0 1 2 3) :=
  Ξ.ev_perm σ _ _ fun c => by simp only [Dbl, coll_comp]

lemma tri_lt (c : Fin 4 → Option ℕ) (h : Tri c 0 1 2 3) : nblocks c < 4 :=
  (nblocks_lt_iff c).2 ⟨0, 1, by decide, h.1⟩

lemma dbl_lt (c : Fin 4 → Option ℕ) (h : Dbl c 0 1 2 3) : nblocks c < 4 :=
  (nblocks_lt_iff c).2 ⟨0, 1, by decide, h.1⟩

/-- rate of one given triple merger among 4 blocks -/
noncomputable def Xi.qq (Ξ : Xi) : ℝ := (Ξ.ev 4 (fun c => Tri c 0 1 2 3)).toReal

/-- rate of `{1,2},{3,4}` merging simultaneously -/
noncomputable def Xi.rr (Ξ : Xi) : ℝ := (Ξ.ev 4 (fun c => Dbl c 0 1 2 3)).toReal

lemma Xi.q42 (Ξ : Xi) : Ξ.q 4 2 = 4 * Ξ.qq + 3 * Ξ.rr := by
  classical
  have h := Ξ.ev_sum (b := 4) (univ : Finset (Fin 7)) (fun c => nblocks c = 2)
    ![fun c => Tri c 0 1 2 3, fun c => Tri c 0 1 3 2, fun c => Tri c 0 2 3 1,
      fun c => Tri c 1 2 3 0, fun c => Dbl c 0 1 2 3, fun c => Dbl c 0 2 1 3,
      fun c => Dbl c 0 3 1 2] ?_
  swap
  · intro c
    obtain ⟨g, hg, hn⟩ := exists_kernel (label c)
    have := id42 g
    simp only [ne_eq, hg, hn] at this
    simp only [Fin.sum_univ_seven, Matrix.cons_val]
    refine Eq.trans ?_ (this.trans ?_) <;> same
  simp only [Fin.sum_univ_seven, Matrix.cons_val] at h
  replace h : Ξ.ev 4 (fun c => nblocks c = 2)
      = Ξ.ev 4 (fun c => Tri c 0 1 2 3) + Ξ.ev 4 (fun c => Tri c 0 1 3 2)
        + Ξ.ev 4 (fun c => Tri c 0 2 3 1) + Ξ.ev 4 (fun c => Tri c 1 2 3 0)
        + Ξ.ev 4 (fun c => Dbl c 0 1 2 3) + Ξ.ev 4 (fun c => Dbl c 0 2 1 3)
        + Ξ.ev 4 (fun c => Dbl c 0 3 1 2) := by
    refine Eq.trans ?_ (h.trans ?_) <;> same
  have t1 : Ξ.ev 4 (fun c => Tri c 0 1 3 2) = Ξ.ev 4 (fun c => Tri c 0 1 2 3) :=
    Ξ.ev_tri (Equiv.swap 2 3)
  have t2 : Ξ.ev 4 (fun c => Tri c 0 2 3 1) = Ξ.ev 4 (fun c => Tri c 0 1 2 3) := by
    refine Eq.trans ?_ (Ξ.ev_tri ((Equiv.swap 1 2).trans (Equiv.swap 1 3)))
    rfl
  have t3 : Ξ.ev 4 (fun c => Tri c 1 2 3 0) = Ξ.ev 4 (fun c => Tri c 0 1 2 3) := by
    refine Eq.trans ?_ (Ξ.ev_tri (finRotate 4))
    rfl
  have d1 : Ξ.ev 4 (fun c => Dbl c 0 2 1 3) = Ξ.ev 4 (fun c => Dbl c 0 1 2 3) :=
    Ξ.ev_dbl (Equiv.swap 1 2)
  have d2 : Ξ.ev 4 (fun c => Dbl c 0 3 1 2) = Ξ.ev 4 (fun c => Dbl c 0 1 2 3) := by
    refine Eq.trans ?_ (Ξ.ev_dbl ((Equiv.swap 1 3).trans (Equiv.swap 1 2)))
    rfl
  rw [t1, t2, t3, d1, d2] at h
  have ft := Ξ.ev_ne_top _ tri_lt
  have fd := Ξ.ev_ne_top _ dbl_lt
  unfold Xi.q Xi.qq Xi.rr
  rw [if_neg (by norm_num), zero_add, h]
  rw [ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add,
    ENNReal.toReal_add, ENNReal.toReal_add]
  · ring
  all_goals simp [ft, fd]

lemma Xi.pp1 (Ξ : Xi) : Ξ.pp 1 = Ξ.pp 2 + Ξ.qq + Ξ.rr := by
  classical
  have h := Ξ.ev_sum (b := 4) (univ : Finset (Fin 3))
    (fun c => Coll (Fin.init (α := fun _ => Option ℕ) c) 0 1 ∧
      ¬ Coll (Fin.init (α := fun _ => Option ℕ) c) 0 2)
    ![fun c => Only c 0 1, fun c => Coll c 0 1 ∧ Coll c 0 3 ∧ nblocks c = 2 ∧ ¬ Coll c 0 2,
      fun c => Dbl c 0 1 2 3] ?_
  swap
  · intro c
    have hi : ∀ s t : Fin 3, s ≠ t → (Coll (Fin.init (α := fun _ => Option ℕ) c) s t
        ↔ Coll c s.castSucc t.castSucc) := by
      intro s t ne
      rw [coll_iff ne, coll_iff (Fin.castSucc_injective _ |>.ne ne)]
      rfl
    have e1 : (Coll (Fin.init (α := fun _ => Option ℕ) c) 0 1) = Coll c 0 1 :=
      propext (hi 0 1 (by decide))
    have e2 : (Coll (Fin.init (α := fun _ => Option ℕ) c) 0 2) = Coll c 0 2 :=
      propext (hi 0 2 (by decide))
    obtain ⟨g, hg, hn⟩ := exists_kernel (label c)
    have := id32 g
    simp only [ne_eq, hg, hn] at this
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    simp only [e1, e2]
    refine Eq.trans ?_ (this.trans ?_) <;> same
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h
  replace h : Ξ.ev 4 (fun c => Coll (Fin.init (α := fun _ => Option ℕ) c) 0 1 ∧
        ¬ Coll (Fin.init (α := fun _ => Option ℕ) c) 0 2)
      = Ξ.ev 4 (fun c => Only c 0 1)
        + Ξ.ev 4 (fun c => Coll c 0 1 ∧ Coll c 0 3 ∧ nblocks c = 2 ∧ ¬ Coll c 0 2)
        + Ξ.ev 4 (fun c => Dbl c 0 1 2 3) := by
    refine Eq.trans ?_ (h.trans ?_) <;> same
  -- the middle event is a triple merger
  have mid : Ξ.ev 4 (fun c => Coll c 0 1 ∧ Coll c 0 3 ∧ nblocks c = 2 ∧ ¬ Coll c 0 2)
      = Ξ.ev 4 (fun c => Tri c 0 1 2 3) := by
    have e : ∀ c : Fin 4 → Option ℕ,
        (Coll c 0 1 ∧ Coll c 0 3 ∧ nblocks c = 2 ∧ ¬ Coll c 0 2) ↔ Tri c 0 1 3 2 := by
      intro c
      obtain ⟨g, hg, hn⟩ := exists_kernel (label c)
      set_option maxRecDepth 100000 in
      have key : ∀ g : Fin 4 → Fin 4, (g 0 = g 1 ∧ g 0 = g 3 ∧ (univ.image g).card = 2 ∧
          ¬ g 0 = g 2) ↔ (g 0 = g 1 ∧ g 0 = g 3 ∧ ¬ g 0 = g 2) := by decide
      have := key g
      simp only [hg, hn] at this
      exact this
    refine Eq.trans ?_ (Ξ.ev_tri (Equiv.swap 2 3))
    refine MeasureTheory.lintegral_congr fun x => ?_
    congr 1
    exact pbox_congr x e
  have lhs : Ξ.ev 4 (fun c => Coll (Fin.init (α := fun _ => Option ℕ) c) 0 1 ∧
      ¬ Coll (Fin.init (α := fun _ => Option ℕ) c) 0 2) = Ξ.ev 3 (fun c => Only c 0 1) := by
    rw [Ξ.ev_init (b := 3) (fun c => Coll c 0 1 ∧ ¬ Coll c 0 2)]
    refine MeasureTheory.lintegral_congr fun x => ?_
    congr 1
    refine pbox_congr x fun c => ?_
    obtain ⟨g, hg, hn⟩ := exists_kernel (label c)
    have key : ∀ g : Fin 3 → Fin 3, (g 0 = g 1 ∧ ¬ g 0 = g 2)
        ↔ (g 0 = g 1 ∧ (univ.image g).card + 1 = 3) := by decide
    have := key g
    simp only [hg, hn] at this
    exact this
  rw [lhs, mid] at h
  have f1 : Ξ.ev 4 (fun c => Only c 0 1) ≠ ⊤ := Ξ.ev_ne_top _ fun c h => by have := h.2; omega
  have ft := Ξ.ev_ne_top _ tri_lt
  have fd := Ξ.ev_ne_top _ dbl_lt
  show (Ξ.kingman : ℝ) + (Ξ.ev 3 (fun c => Only c 0 1)).toReal
    = (Ξ.kingman : ℝ) + (Ξ.ev 4 (fun c => Only c 0 1)).toReal
      + (Ξ.ev 4 (fun c => Tri c 0 1 2 3)).toReal + (Ξ.ev 4 (fun c => Dbl c 0 1 2 3)).toReal
  rw [h, ENNReal.toReal_add, ENNReal.toReal_add]
  · ring
  all_goals simp [f1, ft, fd]

/-! ### The first four entries -/

variable (q : ℕ → ℕ → ℝ)

lemma a_one : a q 1 = 1 := v_self q 1

/-- `a_i = v_i(1) = -1 - ∑_{j=2}^{i-1} v_j - 1`, from the row sums. -/
lemma a_two {q} (g : Good q) : a q 2 = -1 := by
  have h := g.row_sum (i := 2) le_rfl
  rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide), v_self] at h
  unfold a
  linarith

lemma v_sub_one (Ξ : Xi) (hc : Ξ.InClass) (m : ℕ) :
    v Ξ.q (m + 2) (m + 1) = -((m : ℝ) + 2) / 2 := by
  have g := Ξ.good hc
  rw [v_lt _ (by omega), show Ioc (m + 1) (m + 2) = {m + 2} by
    ext x; rw [mem_Ioc, mem_singleton]; omega, sum_singleton, v_self, one_mul, Ξ.q_pair, Ξ.lam_succ,
    Nat.cast_choose_two]
  have hp := (Ξ.pp_pos hc m).ne'
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [show lam Ξ.q (m + 1) + ((m : ℝ) + 1) * Ξ.pp m - lam Ξ.q (m + 1) = ((m : ℝ) + 1) * Ξ.pp m by
    ring]
  field_simp
  ring

lemma a_three (Ξ : Xi) (hc : Ξ.InClass) : a Ξ.q 3 = 1 / 2 := by
  have h := (Ξ.good hc).row_sum (i := 3) (by norm_num)
  rw [show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide), v_self,
    v_sub_one Ξ hc 1] at h
  unfold a
  push_cast at h
  linarith

/-- The explicit formula `a₄ = -(p + r)/(λ₄ - λ₂)`. -/
theorem a_four (Ξ : Xi) (hc : Ξ.InClass) :
    a Ξ.q 4 = -(Ξ.pp 2 + Ξ.rr) / (lam Ξ.q 4 - lam Ξ.q 2) := by
  have g := Ξ.good hc
  have hne : lam Ξ.q 4 - lam Ξ.q 2 ≠ 0 := g.ne (by norm_num) (by norm_num)
  have h := g.row_sum (i := 4) (by norm_num)
  rw [show Icc 1 4 = {1, 2, 3, 4} by decide, sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), v_self, v_sub_one Ξ hc 2] at h
  have h2 := g.eqn (i := 4) (j := 2) (by norm_num) (by norm_num)
  rw [show Ioc 2 4 = {3, 4} by decide, sum_pair (by decide), v_self, v_sub_one Ξ hc 2] at h2
  have q32 : Ξ.q 3 2 = 3 * (Ξ.pp 2 + Ξ.qq + Ξ.rr) := by
    have := Ξ.q_pair 1
    rw [Ξ.pp1] at this
    rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl] at this
    rw [this, show Nat.choose 3 2 = 3 from rfl]
    norm_num
  have l3 : lam Ξ.q 3 = lam Ξ.q 2 + 2 * (Ξ.pp 2 + Ξ.qq + Ξ.rr) := by
    have := Ξ.lam_succ 1
    rw [Ξ.pp1] at this
    exact_mod_cast this
  have l4 : lam Ξ.q 4 = lam Ξ.q 3 + 3 * Ξ.pp 2 := by exact_mod_cast Ξ.lam_succ 2
  rw [q32, Ξ.q42] at h2
  push_cast at h h2
  unfold a
  rw [eq_div_iff hne]
  have hv : v Ξ.q 4 1 = 1 - v Ξ.q 4 2 := by linarith
  rw [hv]
  linear_combination -1 * h2 + l4 + l3

theorem a_four_neg (Ξ : Xi) (hc : Ξ.InClass) : a Ξ.q 4 < 0 := by
  have g := Ξ.good hc
  have hpos : 0 < lam Ξ.q 4 - lam Ξ.q 2 := sub_pos.2 (g.mono (by norm_num) (by norm_num))
  have hr : 0 ≤ Ξ.rr := ENNReal.toReal_nonneg
  rw [a_four Ξ hc]
  exact div_neg_of_neg_of_pos (by linarith [Ξ.pp_pos hc 2]) hpos

/-- The first four entries are nonzero. -/
theorem a_ne_zero_of_le_four (Ξ : Xi) (hc : Ξ.InClass) (i : ℕ) (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    a Ξ.q i ≠ 0 := by
  interval_cases i
  · rw [a_one]; norm_num
  · rw [a_two (Ξ.good hc)]; norm_num
  · rw [a_three Ξ hc]; norm_num
  · exact (a_four_neg Ξ hc).ne

/-- Claim (A): at most `n - 4` zeros for `n ≥ 4`, and none for `n ≤ 4`. -/
theorem claim_A (Ξ : Xi) (hc : Ξ.InClass) (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : IsFactor Ξ.q n U) : zeroCount U ≤ n - 4 := by
  classical
  rw [(Ξ.good hc).zeroCount_eq hU]
  refine le_trans (card_le_card (t := Ioc 4 n) fun i hi => ?_) (by simp)
  rw [mem_filter, mem_Icc] at hi
  rw [mem_Ioc]
  refine ⟨?_, hi.1.2⟩
  by_contra h
  exact a_ne_zero_of_le_four Ξ hc i hi.1.1 (by omega) hi.2

/-- The conjecture holds for `n = 3, 4, 5`, for every `Ξ ∈ 𝒳`. -/
theorem conjecture_holds_small (Ξ : Xi) (hc : Ξ.InClass) (n : ℕ) (h3 : 3 ≤ n) (h5 : n ≤ 5)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsFactor Ξ.q n U) :
    zeroCount U ≤ (n - 1) / 2 - 1 := by
  refine (claim_A Ξ hc n U hU).trans ?_
  interval_cases n <;> decide

end XiZeros
