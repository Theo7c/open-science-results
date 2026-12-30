/- Paintbox identities: marginalisation, exchangeability and the pairwise-merger rates. -/
import XiZeros.Factor

open MeasureTheory
open scoped ENNReal NNReal

namespace XiZeros
open Finset

variable (x : Freq) {b : ℕ}

lemma tsum_opt (f : Option ℕ → ℝ≥0∞) : ∑' o, f o = f none + ∑' i, f (some i) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} ℕ).symm.tsum_eq,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
  simp

lemma tsum_weight (hx : total x ≤ 1) : ∑' o, weight x o = 1 := by
  rw [tsum_opt]
  exact tsub_add_cancel_of_le hx

lemma prob_snoc (c : Fin b → Option ℕ) (o : Option ℕ) :
    prob x (Fin.snoc c o : Fin (b + 1) → Option ℕ) = prob x c * weight x o := by
  simp [prob, Fin.prod_univ_castSucc]

/-- Adding one more block does not change the law of the first `b` (sampling consistency). -/
lemma pbox_init (hx : total x ≤ 1) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    pbox x (b + 1) (fun c => E (Fin.init c)) = pbox x b E := by
  unfold pbox
  rw [← (Fin.snocEquiv (fun _ : Fin (b + 1) => Option ℕ)).tsum_eq, ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  have : ∀ o : Option ℕ,
      (if E (Fin.init (Fin.snocEquiv (fun _ : Fin (b + 1) => Option ℕ) (o, c)))
        then prob x (Fin.snocEquiv (fun _ : Fin (b + 1) => Option ℕ) (o, c)) else 0)
      = (if E c then prob x c else 0) * weight x o := by
    intro o
    show (if E (Fin.init (Fin.snoc c o : Fin (b + 1) → Option ℕ))
      then prob x (Fin.snoc c o : Fin (b + 1) → Option ℕ) else 0) = _
    rw [Fin.init_snoc, prob_snoc]
    split_ifs <;> simp
  rw [tsum_congr this, ENNReal.tsum_mul_left, tsum_weight x hx, mul_one]

/-- Exchangeability. -/
lemma pbox_perm (σ : Equiv.Perm (Fin b)) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    pbox x b (fun c => E (c ∘ σ)) = pbox x b E := by
  unfold pbox
  conv_rhs => rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Option ℕ))).tsum_eq]
  refine tsum_congr fun c => ?_
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl (Option ℕ))) c = c ∘ σ := by
    funext t; simp [Equiv.arrowCongr]
  have p : prob x (c ∘ σ) = prob x c := Equiv.prod_comp σ (fun t => weight x (c t))
  simp only [e, p]

lemma pbox_congr {E F : (Fin b → Option ℕ) → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ c, E c ↔ F c) : pbox x b E = pbox x b F :=
  tsum_congr fun c => by simp only [h c]

/-- Additivity: a pointwise identity between indicators gives one between probabilities. -/
lemma pbox_sum {ι : Type*} (s : Finset ι) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E]
    (F : ι → (Fin b → Option ℕ) → Prop) [∀ i, DecidablePred (F i)]
    (h : ∀ c, (if E c then 1 else 0 : ℕ) = ∑ i ∈ s, if F i c then 1 else 0) :
    pbox x b E = ∑ i ∈ s, pbox x b (F i) := by
  unfold pbox
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun c => ?_
  have : ∀ (P : Prop) [Decidable P], (if P then prob x c else 0)
      = ((if P then 1 else 0 : ℕ) : ℝ≥0∞) * prob x c := by
    intro P _
    split_ifs <;> simp
  simp_rw [this]
  rw [h c, Nat.cast_sum, sum_mul]

/-- Two blocks `s, t` merge. -/
abbrev Coll (c : Fin b → Option ℕ) (s t : Fin b) : Prop := label c s = label c t

lemma coll_iff {c : Fin b → Option ℕ} {s t : Fin b} (h : s ≠ t) :
    Coll c s t ↔ c s = c t ∧ c s ≠ none := by
  unfold Coll label
  cases hs : c s <;> cases ht : c t <;> simp [h]

lemma nblocks_le (c : Fin b → Option ℕ) : nblocks c ≤ b := by
  simpa [nblocks] using card_image_le (s := univ) (f := label c)

lemma nblocks_pos (c : Fin (b + 1) → Option ℕ) : 0 < nblocks c :=
  card_pos.2 (univ_nonempty.image _)

lemma nblocks_lt_iff (c : Fin b → Option ℕ) : nblocks c < b ↔ ∃ s t, s ≠ t ∧ Coll c s t := by
  have : nblocks c = b ↔ Function.Injective (label c) := by
    unfold nblocks
    rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, card_univ, Fintype.card_fin]
  rw [(nblocks_le c).lt_iff_ne, Ne, this, Function.not_injective_iff]
  exact ⟨fun ⟨s, t, h, ne⟩ => ⟨s, t, ne, h⟩, fun ⟨s, t, ne, h⟩ => ⟨s, t, h, ne⟩⟩

lemma measurable_weight (o : Option ℕ) : Measurable fun x : Freq => weight x o := by
  cases o with
  | none =>
    unfold weight total
    exact measurable_const.sub (Measurable.ennreal_tsum fun i =>
      (measurable_pi_apply i).coe_nnreal_ennreal)
  | some i => exact (measurable_pi_apply i).coe_nnreal_ennreal

lemma measurable_pbox (b : ℕ) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    Measurable fun x => pbox x b E := by
  refine Measurable.ennreal_tsum fun c => ?_
  split_ifs
  · exact Finset.measurable_prod _ fun t _ => measurable_weight _
  · exact measurable_const

lemma measurable_sq : Measurable sq :=
  Measurable.ennreal_tsum fun i => ((measurable_pi_apply i).coe_nnreal_ennreal).pow_const 2

/-- A given pair merges with probability `∑ xᵢ²`. -/
lemma pbox_pair2 : pbox x 2 (fun c => Coll c 0 1) = sq x := by
  unfold pbox sq
  rw [← (finTwoArrowEquiv (Option ℕ)).symm.tsum_eq, ENNReal.tsum_prod',
    tsum_opt]
  have h0 : ∀ o₁ o₂ : Option ℕ, Coll ((finTwoArrowEquiv (Option ℕ)).symm (o₁, o₂)) 0 1
      ↔ o₁ = o₂ ∧ o₁ ≠ none := by
    intro o₁ o₂
    rw [coll_iff (by decide)]
    simp
  have hp : ∀ o₁ o₂ : Option ℕ, prob x ((finTwoArrowEquiv (Option ℕ)).symm (o₁, o₂))
      = weight x o₁ * weight x o₂ := by
    intro o₁ o₂
    simp [prob, Fin.prod_univ_two]
  simp only [h0, hp]
  have hn : (∑' o₂ : Option ℕ, if (none : Option ℕ) = o₂ ∧ (none : Option ℕ) ≠ none
      then weight x none * weight x o₂ else 0) = 0 := by simp
  rw [hn, zero_add]
  refine tsum_congr fun i => ?_
  rw [tsum_eq_single (some i)]
  · simp [weight, pow_two]
  · intro o ho
    rw [if_neg]
    exact fun h => ho h.1.symm

lemma pbox_pair01 (hx : total x ≤ 1) (m : ℕ) :
    pbox x (m + 2) (fun c => Coll c 0 1) = sq x := by
  induction m with
  | zero => exact pbox_pair2 x
  | succ m ih =>
    refine Eq.trans ?_ (ih ▸ pbox_init x hx (b := m + 2) (fun c => Coll c 0 1))
    refine pbox_congr x fun c => ?_
    have h0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
    have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
    rw [coll_iff (by simp), coll_iff (by simp), h0, h1]
    rfl

/-- A permutation taking `(0,1)` to any pair of distinct indices. -/
lemma exists_perm2 {s t : Fin (b + 2)} (h : s ≠ t) :
    ∃ σ : Equiv.Perm (Fin (b + 2)), σ 0 = s ∧ σ 1 = t := by
  have h01 : (0 : Fin (b + 2)) ≠ 1 := by simp [Fin.ext_iff]
  set τ := Equiv.swap (0 : Fin (b + 2)) s with hτ
  have hτ0 : τ 0 = s := Equiv.swap_apply_left _ _
  have ht' : τ.symm t ≠ 0 := by
    intro e
    apply h
    rw [← hτ0, ← e, Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap 1 (τ.symm t)).trans τ, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 ht'.symm, hτ0]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

lemma coll_comp (σ : Equiv.Perm (Fin b)) (c : Fin b → Option ℕ) (s t : Fin b) :
    Coll (c ∘ σ) s t ↔ Coll c (σ s) (σ t) := by
  by_cases h : s = t
  · subst h; simp [Coll]
  · rw [coll_iff h, coll_iff (σ.injective.ne h)]; rfl

lemma nblocks_comp (σ : Equiv.Perm (Fin b)) (c : Fin b → Option ℕ) :
    nblocks (c ∘ σ) = nblocks c := by
  have e : label (c ∘ σ) = (Sum.map id σ.symm) ∘ label c ∘ σ := by
    funext t
    cases h : c (σ t) <;> simp [label, h]
  unfold nblocks
  rw [e, ← image_image, ← image_image,
    card_image_of_injective _ (Function.injective_id.sumMap σ.symm.injective)]
  congr 2
  exact image_univ_equiv σ

lemma pbox_coll (hx : total x ≤ 1) {m : ℕ} {s t : Fin (m + 2)} (h : s ≠ t) :
    pbox x (m + 2) (fun c => Coll c s t) = sq x := by
  obtain ⟨σ, h0, h1⟩ := exists_perm2 h
  rw [← pbox_pair01 x hx m, ← pbox_perm x σ (fun c => Coll c 0 1)]
  exact pbox_congr x fun c => by rw [coll_comp, h0, h1]

/-- Every merger event has probability at most `b² ∑ xᵢ²`. -/
lemma pbox_le (hx : total x ≤ 1) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E]
    (hE : ∀ c, E c → nblocks c < b) : pbox x b E ≤ (b * b : ℕ) * sq x := by
  have key : pbox x b E ≤ ∑ p ∈ (univ : Finset (Fin b)).offDiag,
      pbox x b (fun c => Coll c p.1 p.2) := by
    unfold pbox
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine ENNReal.tsum_le_tsum fun c => ?_
    split_ifs with h
    · obtain ⟨s, t, ne, hc⟩ := (nblocks_lt_iff c).1 (hE c h)
      refine le_trans ?_ (single_le_sum (fun _ _ => zero_le)
        (show (s, t) ∈ (univ : Finset (Fin b)).offDiag by simp [ne]))
      exact le_of_eq (if_pos hc).symm
    · exact zero_le
  refine key.trans ?_
  have hp : ∀ p ∈ (univ : Finset (Fin b)).offDiag, pbox x b (fun c => Coll c p.1 p.2) = sq x := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_offDiag.1 hp).2.2
    match b, p, hne with
    | 0, p, _ => exact p.1.elim0
    | 1, p, h => exact absurd (Subsingleton.elim _ _) h
    | m + 2, _, h => exact pbox_coll x hx h
  rw [sum_congr rfl hp, sum_const, nsmul_eq_mul]
  gcongr
  rw [offDiag_card, card_univ, Fintype.card_fin]
  exact Nat.sub_le _ _

/-! ### Rates -/

variable (Ξ : Xi)

lemma Xi.ev_ne_top (E : (Fin b → Option ℕ) → Prop) [DecidablePred E]
    (hE : ∀ c, E c → nblocks c < b) : Ξ.ev b E ≠ ⊤ := by
  have h : Ξ.ev b E ≤ ∫⁻ _ : Freq, ((b * b : ℕ) : ℝ≥0∞) ∂Ξ.nu := by
    refine lintegral_mono_ae ?_
    filter_upwards [Ξ.simplex] with x hx
    exact ENNReal.div_le_of_le_mul (pbox_le x hx E hE)
  refine ne_top_of_le_ne_top ?_ h
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)

lemma Xi.ev_sum {ι : Type*} (s : Finset ι) (E : (Fin b → Option ℕ) → Prop) [DecidablePred E]
    (F : ι → (Fin b → Option ℕ) → Prop) [∀ i, DecidablePred (F i)]
    (h : ∀ c, (if E c then 1 else 0 : ℕ) = ∑ i ∈ s, if F i c then 1 else 0) :
    Ξ.ev b E = ∑ i ∈ s, Ξ.ev b (F i) := by
  unfold Xi.ev
  rw [← lintegral_finsetSum s (fun i _ => by
    exact (measurable_pbox b (F i)).div measurable_sq)]
  refine lintegral_congr fun x => ?_
  rw [pbox_sum x s E F h]
  simp_rw [div_eq_mul_inv, sum_mul]

lemma Xi.ev_perm (σ : Equiv.Perm (Fin b)) (E F : (Fin b → Option ℕ) → Prop) [DecidablePred E]
    [DecidablePred F] (h : ∀ c, F c ↔ E (c ∘ σ)) : Ξ.ev b F = Ξ.ev b E := by
  unfold Xi.ev
  refine lintegral_congr fun x => ?_
  rw [← pbox_perm x σ E, pbox_congr x h]

lemma Xi.ev_init (E : (Fin b → Option ℕ) → Prop) [DecidablePred E] :
    Ξ.ev (b + 1) (fun c => E (Fin.init c)) = Ξ.ev b E := by
  refine lintegral_congr_ae ?_
  filter_upwards [Ξ.simplex] with x hx
  rw [pbox_init x hx E]

/-- The only merger is that of `s` and `t`. -/
abbrev Only (c : Fin b → Option ℕ) (s t : Fin b) : Prop := Coll c s t ∧ nblocks c + 1 = b

/-- `p_b`: rate at which one given pair of `b` blocks merges and nothing else happens. -/
noncomputable def Xi.pp (Ξ : Xi) (m : ℕ) : ℝ :=
  Ξ.kingman + (Ξ.ev (m + 2) (fun c => Only c 0 1)).toReal

lemma only_unique {c : Fin b → Option ℕ} {s t u w : Fin b} (hst : s ≠ t) (huw : u ≠ w)
    (h : Only c s t) (h' : Coll c u w) :
    (u = s ∧ w = t) ∨ (u = t ∧ w = s) := by
  have himg : univ.image (label c) = (univ.erase t).image (label c) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : z = t
      · exact ⟨s, hst, hz ▸ h.1⟩
      · exact ⟨z, hz, rfl⟩
    · rintro ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩
  have hinj : Set.InjOn (label c) (univ.erase t : Finset (Fin b)) := by
    rw [← card_image_iff, ← himg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := h.2
    unfold nblocks at this
    omega
  have inj : ∀ y z, y ≠ t → z ≠ t → Coll c y z → y = z := fun y z hy hz e =>
    hinj (by simpa using hy) (by simpa using hz) e
  by_cases hu : u = t
  · have hw : w ≠ t := fun e => huw (hu.trans e.symm)
    have : w = s := inj w s hw hst (by
      show label c w = label c s
      rw [← h', hu, ← h.1])
    exact Or.inr ⟨hu, this⟩
  · by_cases hw : w = t
    · have : u = s := inj u s hu hst (by
        show label c u = label c s
        rw [h', hw, ← h.1])
      exact Or.inl ⟨this, hw⟩
    · exact absurd (inj u w hu hw h') huw

lemma Xi.ev_only (Ξ : Xi) {m : ℕ} {s t : Fin (m + 2)} (h : s ≠ t) :
    Ξ.ev (m + 2) (fun c => Only c s t) = Ξ.ev (m + 2) (fun c => Only c 0 1) := by
  obtain ⟨σ, h0, h1⟩ := exists_perm2 h
  refine Ξ.ev_perm σ _ _ fun c => ?_
  show Coll c s t ∧ nblocks c + 1 = m + 2
    ↔ Coll (c ∘ σ) 0 1 ∧ nblocks (c ∘ σ) + 1 = m + 2
  rw [coll_comp, h0, h1, nblocks_comp]

/-- `Q_{b,b-1} = C(b,2) p_b`. -/
lemma Xi.q_pair (m : ℕ) : Ξ.q (m + 2) (m + 1) = ((m + 2).choose 2 : ℝ) * Ξ.pp m := by
  have hsum : Ξ.ev (m + 2) (fun c => nblocks c = m + 1)
      = ∑ p ∈ (univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 < p.2),
          Ξ.ev (m + 2) (fun c => Only c p.1 p.2) := by
    refine Ξ.ev_sum _ _ _ fun c => ?_
    split_ifs with h
    · obtain ⟨s, t, ne, hc⟩ := (nblocks_lt_iff c).1 (by omega : nblocks c < m + 2)
      wlog hlt : s < t generalizing s t
      · exact this t s ne.symm hc.symm (lt_of_le_of_ne (not_lt.1 hlt) ne.symm)
      have ho : Only c s t := ⟨hc, by omega⟩
      rw [sum_eq_single (s, t)]
      · rw [if_pos ho]
      · rintro ⟨u, w⟩ huw hne
        rw [if_neg]
        intro ho'
        simp only [mem_filter, mem_univ, true_and] at huw
        rcases only_unique ne huw.ne ho ho'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne rfl
        · exact lt_asymm hlt huw
      · intro hn
        exact absurd (by simpa using hlt) hn
    · symm
      refine sum_eq_zero fun p _ => if_neg fun ho => h ?_
      have := ho.2
      omega
  have hcard : ((univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 < p.2)).card
      = (m + 2).choose 2 := by
    have : ∀ n : ℕ, ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card
        = n.choose 2 := by
      intro n
      rw [card_filter, Fintype.sum_prod_type_right]
      have h1 : ∀ t : Fin n, (∑ s : Fin n, if s < t then 1 else 0) = t.val := by
        intro t
        rw [← card_filter, filter_gt_eq_Iio, Fin.card_Iio]
      simp only [h1]
      rw [Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id, Nat.choose_two_right]
    exact this _
  have hconst : ∀ p ∈ (univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 < p.2),
      Ξ.ev (m + 2) (fun c => Only c p.1 p.2) = Ξ.ev (m + 2) (fun c => Only c 0 1) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact Ξ.ev_only hp.ne
  unfold Xi.q Xi.pp
  rw [if_pos rfl, hsum, sum_congr rfl hconst, sum_const, hcard, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

/-- `λ_b` is the total rate of the event "fewer than `b` blocks". -/
lemma Xi.lam_eq (m : ℕ) : lam Ξ.q (m + 1) = Ξ.kingman * ((m + 1).choose 2 : ℝ)
    + (Ξ.ev (m + 1) (fun c => nblocks c < m + 1)).toReal := by
  have hsum : Ξ.ev (m + 1) (fun c => nblocks c < m + 1)
      = ∑ j ∈ range (m + 1), Ξ.ev (m + 1) (fun c => nblocks c = j) := by
    refine Ξ.ev_sum _ _ _ fun c => ?_
    simp [sum_ite_eq, mem_range]
  have hfin : ∀ j ∈ range (m + 1), Ξ.ev (m + 1) (fun c => nblocks c = j) ≠ ⊤ := by
    intro j hj
    rw [mem_range] at hj
    exact Ξ.ev_ne_top _ fun c h => by omega
  rw [hsum, ENNReal.toReal_sum hfin]
  unfold lam Xi.q
  rw [sum_add_distrib]
  congr 1
  rw [sum_eq_single m]
  · simp
  · intro j _ hj
    rw [if_neg (by omega)]
  · intro h
    exact absurd (self_mem_range_succ m) h

/-- Lemma 4.7: `λ_{k+1} - λ_k = k p_{k+1}`. -/
lemma Xi.lam_succ (m : ℕ) : lam Ξ.q (m + 2) = lam Ξ.q (m + 1) + (m + 1 : ℕ) * Ξ.pp m := by
  classical
  have hsum : Ξ.ev (m + 2) (fun c => nblocks c < m + 2)
      = Ξ.ev (m + 2) (fun c => nblocks (Fin.init c) < m + 1)
        + ∑ s : Fin (m + 1), Ξ.ev (m + 2) (fun c => Only c s.castSucc (Fin.last _)) := by
    have h2 := Ξ.ev_sum (b := m + 2) (univ : Finset (Option (Fin (m + 1))))
      (fun c => nblocks c < m + 2)
      (fun o c => o.elim (nblocks (Fin.init c) < m + 1)
        (fun s => ¬ nblocks (Fin.init c) < m + 1 ∧ Only c s.castSucc (Fin.last _))) ?_
    · rw [h2, Fintype.sum_option]
      congr 1
      · refine lintegral_congr fun x => ?_
        congr 1
        unfold pbox
        exact tsum_congr fun c => by congr 1
      refine sum_congr rfl fun s _ => ?_
      refine lintegral_congr fun x => ?_
      congr 1
      suffices ∀ c : Fin (m + 2) → Option ℕ,
          (¬ nblocks (Fin.init c) < m + 1 ∧ Only c s.castSucc (Fin.last _))
            ↔ Only c s.castSucc (Fin.last _) by
        unfold pbox
        exact tsum_congr fun c => if_congr (this c) rfl rfl
      refine fun c => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      intro hlt
      obtain ⟨u, w, ne, hc⟩ := (nblocks_lt_iff _).1 hlt
      have hc' : Coll c u.castSucc w.castSucc :=
        (coll_iff (Fin.castSucc_injective _ |>.ne ne)).2 ((coll_iff ne).1 hc)
      rcases only_unique (Fin.castSucc_lt_last s).ne (Fin.castSucc_injective _ |>.ne ne) h hc' with
        ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (Fin.castSucc_lt_last w).ne h2
      · exact (Fin.castSucc_lt_last u).ne h1
    · intro c
      have key : (if nblocks c < m + 2 then 1 else 0 : ℕ)
          = (if nblocks (Fin.init c) < m + 1 then 1 else 0)
            + ∑ s : Fin (m + 1), (if ¬nblocks (Fin.init c) < m + 1 ∧
                Only c s.castSucc (Fin.last _) then 1 else 0) := by
        by_cases hi : nblocks (Fin.init c) < m + 1
        · rw [if_pos hi]
          have : nblocks c < m + 2 := by
            obtain ⟨u, w, ne, hc⟩ := (nblocks_lt_iff _).1 hi
            exact (nblocks_lt_iff c).2 ⟨_, _, Fin.castSucc_injective _ |>.ne ne,
              (coll_iff (Fin.castSucc_injective _ |>.ne ne)).2 ((coll_iff ne).1 hc)⟩
          rw [if_pos this]
          simp [hi]
        · rw [if_neg hi, zero_add]
          have hinit : ∀ u w : Fin (m + 1), Coll c u.castSucc w.castSucc → u = w := by
            intro u w h
            by_contra ne
            exact hi ((nblocks_lt_iff _).2 ⟨u, w, ne,
              (coll_iff ne).2 ((coll_iff (Fin.castSucc_injective _ |>.ne ne)).1 h)⟩)
          by_cases h : nblocks c < m + 2
          · rw [if_pos h]
            have hex : ∃ s : Fin (m + 1), Coll c s.castSucc (Fin.last _) := by
              obtain ⟨u, w, ne, hc⟩ := (nblocks_lt_iff c).1 h
              induction u using Fin.lastCases with
              | last =>
                induction w using Fin.lastCases with
                | last => exact absurd rfl ne
                | cast w => exact ⟨w, hc.symm⟩
              | cast u =>
                induction w using Fin.lastCases with
                | last => exact ⟨u, hc⟩
                | cast w => exact absurd (by rw [hinit u w hc]) ne
            obtain ⟨s, hs⟩ := hex
            have huniq : ∀ s' : Fin (m + 1), Coll c s'.castSucc (Fin.last _) → s' = s :=
              fun s' h' => hinit s' s (h'.trans hs.symm)
            have hn : nblocks c + 1 = m + 2 := by
              have himg : univ.image (label c)
                  = (univ.image Fin.castSucc).image (label c) := by
                ext y
                simp only [mem_image, mem_univ, true_and]
                constructor
                · rintro ⟨z, rfl⟩
                  induction z using Fin.lastCases with
                  | last => exact ⟨_, ⟨s, rfl⟩, hs⟩
                  | cast z => exact ⟨_, ⟨z, rfl⟩, rfl⟩
                · rintro ⟨z, _, rfl⟩
                  exact ⟨z, rfl⟩
              have hinj : Set.InjOn (label c) (univ.image (Fin.castSucc (n := m + 1))) := by
                intro y hy z hz e
                simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hy hz
                obtain ⟨u, rfl⟩ := hy
                obtain ⟨w, rfl⟩ := hz
                rw [hinit u w e]
              unfold nblocks
              rw [himg, card_image_of_injOn hinj,
                card_image_of_injective _ (Fin.castSucc_injective _)]
              simp
            rw [sum_eq_single s]
            · rw [if_pos ⟨hi, hs, hn⟩]
            · intro s' _ hne
              rw [if_neg]
              exact fun ho => hne (huniq s' ho.2.1)
            · simp
          · rw [if_neg h]
            symm
            refine sum_eq_zero fun s _ => if_neg fun ho => h ?_
            have := ho.2.2
            omega
      rw [Fintype.sum_option]
      convert key using 6
      all_goals first | rfl | exact Iff.rfl | skip
  have hfirst : Ξ.ev (m + 2) (fun c => nblocks (Fin.init c) < m + 1)
      = Ξ.ev (m + 1) (fun c => nblocks c < m + 1) :=
    Ξ.ev_init (b := m + 1) (fun c => nblocks c < m + 1)
  have honly : ∀ s : Fin (m + 1), Ξ.ev (m + 2) (fun c => Only c s.castSucc (Fin.last _))
      = Ξ.ev (m + 2) (fun c => Only c 0 1) :=
    fun s => Ξ.ev_only (Fin.castSucc_lt_last s).ne
  have f1 : Ξ.ev (m + 1) (fun c => nblocks c < m + 1) ≠ ⊤ := Ξ.ev_ne_top _ fun _ h => h
  have f2 : Ξ.ev (m + 2) (fun c => Only c 0 1) ≠ ⊤ :=
    Ξ.ev_ne_top _ fun c h => by have := h.2; omega
  rw [Ξ.lam_eq (m + 1), Ξ.lam_eq m, hsum, hfirst]
  simp only [honly, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.toReal_add f1 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) f2),
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  unfold Xi.pp
  have hc : ((m + 1 + 1).choose 2 : ℝ) = ((m + 1).choose 2 : ℝ) + (m + 1 : ℕ) := by
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
    push_cast
    ring
  rw [show (Ξ.ev (m + 1 + 1) fun c => Only c 0 1) = Ξ.ev (m + 2) fun c => Only c 0 1 from rfl,
    hc]
  ring

lemma Xi.q_zero (k : ℕ) (hk : 1 ≤ k) : Ξ.q k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h0 : Ξ.ev (m + 1) (fun c => nblocks c = 0) = 0 := by
    unfold Xi.ev
    have : ∀ x, pbox x (m + 1) (fun c => nblocks c = 0) = 0 := by
      intro x
      unfold pbox
      exact ENNReal.tsum_eq_zero.2 fun c => if_neg (nblocks_pos c).ne'
    simp [this]
  unfold Xi.q
  rw [h0]
  split_ifs with h
  · have : m = 0 := by omega
    subst this
    simp
  · simp

/-- For `Ξ ∈ 𝒳` every `p_b` is positive. -/
lemma Xi.pp_pos (h : Ξ.InClass) (m : ℕ) : 0 < Ξ.pp m := by
  have := h (m + 2) (by omega)
  rw [show m + 2 - 1 = m + 1 from rfl, Ξ.q_pair] at this
  exact pos_of_mul_pos_right this (Nat.cast_nonneg _)

/-- The `λ_b` of a `Ξ ∈ 𝒳` are strictly increasing, so Lemma 2.5 applies. -/
lemma Xi.good (h : Ξ.InClass) : Good Ξ.q where
  zero := Ξ.q_zero
  inc k hk := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Ξ.lam_succ m]
    have : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    nlinarith [mul_pos this (Ξ.pp_pos h m)]

end XiZeros
