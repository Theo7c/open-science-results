import SB10.Shuffle

/-!
# Theorem 1: independent data give a mean of exactly zero

`μ` is the law of one `X`, `ν` of one `Y`; independence of `X` and `Y` is the product `μ.prod ν`,
and `N = n + 1` iid points are `Measure.pi fun _ => μ.prod ν`.
-/

namespace SB10

open Finset Equiv MeasureTheory Metric

variable {n : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The law of the sample. -/
noncomputable abbrev sampleLaw (n : ℕ) (μ : Measure E) (ν : Measure F) :
    Measure (Fin (n + 1) → E × F) := Measure.pi fun _ => μ.prod ν

/-! ## Measurability and boundedness -/

section meas
variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_card (p : Ω → Fin n → Prop) [∀ ω, DecidablePred (p ω)]
    (hp : ∀ j, MeasurableSet {ω | p ω j}) : Measurable fun ω => #{j | p ω j} := by
  simp_rw [card_filter]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (hp j) measurable_const measurable_const

variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {a b : Ω → Fin n → ℝ}
  (ha : ∀ j, Measurable fun ω => a ω j) (hb : ∀ j, Measurable fun ω => b ω j)
include hk hkn ha hb

lemma measurable_joint (j : Fin n) : Measurable fun ω => joint (a ω) (b ω) j :=
  (ha j).max (hb j)

lemma measurableSet_lt_kth {f : Ω → ℝ} (hf : Measurable f) :
    MeasurableSet {ω | f ω < kth k (joint (a ω) (b ω))} := by
  simp_rw [lt_kth_iff hk hkn]
  exact measurableSet_lt (measurable_card _ fun j =>
    measurableSet_le (measurable_joint hk hkn ha hb j) hf) measurable_const

lemma measurableSet_mem_nbrs (l : Fin n) : MeasurableSet {ω | l ∈ nbrs k (a ω) (b ω)} := by
  have : {ω | l ∈ nbrs k (a ω) (b ω)}
      = {ω | kth k (joint (a ω) (b ω)) < joint (a ω) (b ω) l}ᶜ := by
    ext ω; simp [nbrs]
  rw [this]
  refine MeasurableSet.compl ?_
  have h : ∀ ω x, kth k (joint (a ω) (b ω)) < x ↔ k ≤ #{j | joint (a ω) (b ω) j < x} := by
    intro ω x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint (a ω) (b ω))
      refine le_trans ((kth_le_iff hk hkn (joint (a ω) (b ω)) (kth k (joint (a ω) (b ω)))).1 le_rfl)
        (card_le_card fun j hj => ?_)
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hx
    · intro hc
      have hne : ({j | joint (a ω) (b ω) j < x} : Finset (Fin n)).Nonempty :=
        card_pos.1 (by omega)
      obtain ⟨r, hr, hmax⟩ := exists_max_image _ (joint (a ω) (b ω)) hne
      refine lt_of_le_of_lt ((kth_le_iff hk hkn _ (joint (a ω) (b ω) r)).2
        (le_trans hc (card_le_card fun j hj => ?_))) (mem_filter.1 hr).2
      simp only [mem_filter, mem_univ, true_and]
      exact hmax j hj
  simp_rw [h]
  exact measurableSet_le measurable_const (measurable_card _ fun j =>
    measurableSet_lt (measurable_joint hk hkn ha hb j) (measurable_joint hk hkn ha hb l))

lemma measurable_nX : Measurable fun ω => nX k (a ω) (b ω) :=
  measurable_card _ fun j => measurableSet_lt_kth hk hkn ha hb (ha j)

lemma measurable_mX : Measurable fun ω => mX k (a ω) (b ω) := by
  refine measurable_card _ fun j => ?_
  have : {ω | a ω j ≤ maxOn (nbrs k (a ω) (b ω)) (a ω)}
      = ⋃ l, {ω | l ∈ nbrs k (a ω) (b ω)} ∩ {ω | a ω j ≤ a ω l} := by
    ext ω
    obtain ⟨p, hp⟩ := exists_eq_kth hk hkn (joint (a ω) (b ω))
    have hne : (nbrs k (a ω) (b ω)).Nonempty := ⟨p, by simp [nbrs, hp]⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, maxOn, dite_eq_left hne,
      le_sup'_iff]
  rw [this]
  exact MeasurableSet.iUnion fun l =>
    (measurableSet_mem_nbrs hk hkn ha hb l).inter (measurableSet_le (ha j) (ha l))

lemma measurable_nY : Measurable fun ω => nY k (a ω) (b ω) := by
  simp_rw [← nX_swap k (a _) (b _)]
  exact measurable_nX hk hkn hb ha

lemma measurable_mY : Measurable fun ω => mY k (a ω) (b ω) := by
  simp_rw [← mX_swap k (a _) (b _)]
  exact measurable_mX hk hkn hb ha

end meas

lemma integrable_of_count {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (g : ℕ → ℝ) {c : Ω → ℕ} (hc : Measurable c) (hle : ∀ ω, c ω ≤ n) :
    Integrable (fun ω => g (c ω)) P := by
  refine Integrable.of_bound ((Measurable.of_discrete (f := g)).comp hc).aestronglyMeasurable
    (∑ t ∈ range (n + 1), ‖g t‖) (Filter.Eventually.of_forall fun ω => ?_)
  exact single_le_sum (f := fun t => ‖g t‖) (fun t _ => norm_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le (hle ω)))

lemma measurable_dist'_fst (i : Fin (n + 1)) (j : Fin n) :
    Measurable fun p : (Fin (n + 1) → E) × (Fin (n + 1) → F) => dist' p.1 i j :=
  by
  unfold dist'
  exact (((measurable_pi_apply (i.succAbove j)).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_fst)).norm

lemma measurable_dist'_snd (i : Fin (n + 1)) (j : Fin n) :
    Measurable fun p : (Fin (n + 1) → E) × (Fin (n + 1) → F) => dist' p.2 i j :=
  by
  unfold dist'
  exact (((measurable_pi_apply (i.succAbove j)).comp measurable_snd).sub
    ((measurable_pi_apply i).comp measurable_snd)).norm

lemma card_fin_le (s : Finset (Fin n)) : #s ≤ n := le_trans (card_le_univ _) (by simp)

section integrable
variable {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
  (P : Measure ((Fin (n + 1) → E) × (Fin (n + 1) → F))) [IsFiniteMeasure P]
include hk hkn

lemma integrable_ksg1 : Integrable (fun p => ksg1 k p.1 p.2) P := by
  unfold ksg1
  refine (integrable_const _).sub (Integrable.const_mul
    (integrable_finsetSum _ fun i _ => Integrable.add ?_ ?_) _)
  · exact integrable_of_count (n := n) P (fun c => psi (c + 1))
      (measurable_nX hk hkn (measurable_dist'_fst i) (measurable_dist'_snd i))
      fun _ => card_fin_le _
  · exact integrable_of_count (n := n) P (fun c => psi (c + 1))
      (measurable_nY hk hkn (measurable_dist'_fst i) (measurable_dist'_snd i))
      fun _ => card_fin_le _

lemma integrable_ksg2 : Integrable (fun p => ksg2 k p.1 p.2) P := by
  unfold ksg2
  refine (integrable_const _).sub (Integrable.const_mul
    (integrable_finsetSum _ fun i _ => Integrable.add ?_ ?_) _)
  · exact integrable_of_count (n := n) P psi
      (measurable_mX hk hkn (measurable_dist'_fst i) (measurable_dist'_snd i))
      fun _ => card_fin_le _
  · exact integrable_of_count (n := n) P psi
      (measurable_mY hk hkn (measurable_dist'_fst i) (measurable_dist'_snd i))
      fun _ => card_fin_le _

end integrable

/-! ## Shuffling the y's does not change the law -/

section theorem1
variable (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Splitting the sample into its x's and y's. -/
lemma split_sample : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin (n + 1)))
    (sampleLaw n μ ν) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) :=
  measurePreserving_arrowProdEquivProdArrow E F (Fin (n + 1)) (fun _ => μ) (fun _ => ν)

lemma shuffle_preserving (σ : Perm (Fin (n + 1))) :
    MeasurePreserving (fun y : Fin (n + 1) → F => y ∘ σ)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => F) (fun _ => ν) σ.symm
  have e : (fun y : Fin (n + 1) → F => y ∘ σ)
      = MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => F) σ.symm := by
    funext y i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => F) σ.symm y (σ i)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  rw [e]; exact h

/-- Averaging over shuffles: a function whose shuffle sum vanishes a.e. has mean zero. -/
lemma integral_eq_zero_of_shuffles (f : (Fin (n + 1) → E) × (Fin (n + 1) → F) → ℝ)
    (hf : Integrable f ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)))
    (h : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
      ∑ σ : Perm (Fin (n + 1)), f (p.1, p.2 ∘ σ) = 0) :
    ∫ p, f p ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) = 0 := by
  set Q := (Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ : Fin (n + 1) => ν) with hQ
  have mp : ∀ σ : Perm (Fin (n + 1)), MeasurePreserving
      (Prod.map id fun y : Fin (n + 1) → F => y ∘ σ) Q Q :=
    fun σ => (MeasurePreserving.id _).prod (shuffle_preserving ν σ)
  have hint : ∀ σ : Perm (Fin (n + 1)), Integrable (fun p => f (p.1, p.2 ∘ σ)) Q :=
    fun σ => (mp σ).integrable_comp_of_integrable hf
  have heq : ∀ σ : Perm (Fin (n + 1)), ∫ p, f (p.1, p.2 ∘ σ) ∂Q = ∫ p, f p ∂Q := by
    intro σ
    have hf' : AEStronglyMeasurable f (Measure.map (Prod.map id fun y => y ∘ σ) Q) := by
      rw [(mp σ).map_eq]; exact hf.aestronglyMeasurable
    have := integral_map (mp σ).measurable.aemeasurable hf'
    rw [(mp σ).map_eq] at this
    exact this.symm
  have : ∫ p, ∑ σ : Perm (Fin (n + 1)), f (p.1, p.2 ∘ σ) ∂Q = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) h, integral_zero]
  rw [integral_finsetSum _ fun σ _ => hint σ, sum_congr rfl fun σ _ => heq σ, sum_const,
    nsmul_eq_mul] at this
  refine (mul_eq_zero.1 this).resolve_left ?_
  exact Nat.cast_ne_zero.2 (card_ne_zero.2 univ_nonempty)

/-- Ties are absent a.e. after every shuffle, so the hypothesis of Corollary 2 holds a.e. -/
lemma ae_noTiesCross (hT : ∀ᵐ s ∂(sampleLaw n μ ν), NoTies (fun i => (s i).1) fun i => (s i).2) :
    ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
      NoTiesCross p.1 p.2 := by
  have hQ : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
      NoTies p.1 p.2 :=
    ((split_sample μ ν).symm _).quasiMeasurePreserving.ae hT
  have hσ : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
      ∀ σ : Perm (Fin (n + 1)), NoTies p.1 (p.2 ∘ σ) := by
    rw [ae_all_iff]
    exact fun σ => ((MeasurePreserving.id _).prod
      (shuffle_preserving ν σ)).quasiMeasurePreserving.ae hQ
  filter_upwards [hσ] with p hp i l
  have := hp (extend i l 1) i
  rwa [dist'_shuffle, Perm.coe_one, Function.comp_id] at this

/-- **Theorem 1, first estimator** (under Assumption T). `N = n + 1`, `1 ≤ k ≤ N - 1`. -/
theorem theorem1_first {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hT : ∀ᵐ s ∂(sampleLaw n μ ν), NoTies (fun i => (s i).1) fun i => (s i).2) :
    Integrable (fun s => ksg1 k (fun i => (s i).1) fun i => (s i).2) (sampleLaw n μ ν) ∧
      ∫ s, ksg1 k (fun i => (s i).1) (fun i => (s i).2) ∂(sampleLaw n μ ν) = 0 := by
  have hi := integrable_ksg1 (E := E) (F := F) hk hkn
    ((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν))
  refine ⟨(split_sample μ ν).integrable_comp_of_integrable hi, ?_⟩
  refine ((split_sample μ ν).integral_comp' (fun p => ksg1 k p.1 p.2)).trans ?_
  refine integral_eq_zero_of_shuffles μ ν _ hi ?_
  filter_upwards [ae_noTiesCross μ ν hT] with p hp
  exact corollary2_first hk hkn _ _ hp

/-- **Theorem 1, second estimator** (under Assumption T). -/
theorem theorem1_second {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hT : ∀ᵐ s ∂(sampleLaw n μ ν), NoTies (fun i => (s i).1) fun i => (s i).2) :
    Integrable (fun s => ksg2 k (fun i => (s i).1) fun i => (s i).2) (sampleLaw n μ ν) ∧
      ∫ s, ksg2 k (fun i => (s i).1) (fun i => (s i).2) ∂(sampleLaw n μ ν) = 0 := by
  have hi := integrable_ksg2 (E := E) (F := F) hk hkn
    ((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν))
  refine ⟨(split_sample μ ν).integrable_comp_of_integrable hi, ?_⟩
  refine ((split_sample μ ν).integral_comp' (fun p => ksg2 k p.1 p.2)).trans ?_
  refine integral_eq_zero_of_shuffles μ ν _ hi ?_
  filter_upwards [ae_noTiesCross μ ν hT] with p hp
  exact corollary2_second hk hkn _ _ hp

end theorem1

end SB10
