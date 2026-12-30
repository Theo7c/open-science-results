/- Λ-coalescents `Λ(dx) = x² μ(dx)`, `μ` on `(0,1)`, as a special case of the Ξ objects. -/
import XiZeros.PartA

open MeasureTheory
open Set (Ioo Icc)
open scoped ENNReal NNReal

namespace XiZeros
open Finset

/-- the frequency vector `(z, 0, 0, …)` -/
noncomputable def embed (z : ℝ) : Freq := fun i => if i = 0 then z.toNNReal else 0

lemma measurable_embed : Measurable embed := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold embed
  split_ifs
  · exact measurable_real_toNNReal
  · exact measurable_const

lemma total_embed (z : ℝ) : total (embed z) = ENNReal.ofReal z := by
  unfold total
  rw [tsum_eq_single 0]
  · rfl
  · intro i hi; simp [embed, hi]

lemma sq_embed (z : ℝ) : sq (embed z) = (ENNReal.ofReal z) ^ 2 := by
  unfold XiZeros.sq
  rw [tsum_eq_single 0]
  · rfl
  · intro i hi; simp [embed, hi]

/-- A finite measure `μ` carried by `(0,1)`. -/
structure Good01 (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  supp : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) 1

/-- `Λ = x² μ`, seen as a `Ξ` carried by the vectors `(x, 0, 0, …)`. -/
noncomputable def xiOf (μ : Measure ℝ) (h : Good01 μ) : Xi where
  kingman := 0
  nu := (μ.withDensity fun z => ENNReal.ofReal (z ^ 2)).map embed
  finite := by
    haveI := h.finite
    haveI : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (z ^ 2)) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_)
      rw [← lintegral_one]
      refine lintegral_mono_ae ?_
      filter_upwards [h.supp] with z hz
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hz.1.le hz.2.le)
    infer_instance
  simplex := by
    have hm : MeasurableSet {x : Freq | total x ≤ 1} :=
      measurableSet_le (Measurable.ennreal_tsum fun i =>
        (measurable_pi_apply i).coe_nnreal_ennreal) measurable_const
    rw [ae_map_iff measurable_embed.aemeasurable hm]
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h.supp] with z hz
    rw [total_embed]
    exact ENNReal.ofReal_le_one.2 hz.2.le
  nonzero := by
    have hm : MeasurableSet {x : Freq | x ≠ 0} := (measurableSet_singleton 0).compl
    rw [ae_map_iff measurable_embed.aemeasurable hm]
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h.supp] with z hz e
    have := congrFun e 0
    simp [embed] at this
    exact absurd this (not_le.2 hz.1)

lemma xiOf_ev (μ : Measure ℝ) (h : Good01 μ) (b : ℕ) (E : (Fin b → Option ℕ) → Prop)
    [DecidablePred E] : (xiOf μ h).ev b E = ∫⁻ z, pbox (embed z) b E ∂μ := by
  have hm : Measurable fun x => pbox x b E / XiZeros.sq x :=
    (measurable_pbox b E).div measurable_sq
  unfold Xi.ev xiOf
  rw [lintegral_map hm measurable_embed, lintegral_withDensity_eq_lintegral_mul]
  · refine lintegral_congr_ae ?_
    filter_upwards [h.supp] with z hz
    simp only [Pi.mul_apply, sq_embed]
    rw [← ENNReal.ofReal_pow hz.1.le, ENNReal.mul_div_cancel]
    · exact (ENNReal.ofReal_pos.2 (pow_pos hz.1 2)).ne'
    · exact ENNReal.ofReal_ne_top
  · exact (measurable_id.pow_const 2).ennreal_ofReal
  · exact hm.comp measurable_embed

/-- the colouring in which exactly the blocks of `S` take colour `0` -/
def cS {b : ℕ} (S : Finset (Fin b)) : Fin b → Option ℕ := fun t => if t ∈ S then some 0 else none

lemma cS_inj (b : ℕ) : Function.Injective (cS (b := b)) := by
  intro S T h
  ext t
  have := congrFun h t
  unfold cS at this
  split_ifs at this <;> simp_all

lemma nblocks_cS {b : ℕ} (S : Finset (Fin b)) (hS : S.Nonempty) :
    nblocks (cS S) = b - S.card + 1 := by
  have e : univ.image (label (cS S)) = insert (Sum.inl 0) ((univ \ S).image Sum.inr) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t ∈ S
      · exact Or.inl (by simp [label, cS, ht])
      · exact Or.inr ⟨t, ht, by simp [label, cS, ht]⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · obtain ⟨t, ht⟩ := hS
        exact ⟨t, by simp [label, cS, ht]⟩
      · exact ⟨t, by simp [label, cS, ht]⟩
  unfold nblocks
  rw [e, card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inr_injective,
    ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]

lemma nblocks_cS_empty (b : ℕ) : nblocks (cS (∅ : Finset (Fin b))) = b := by
  have e : label (cS (∅ : Finset (Fin b))) = Sum.inr := by
    funext t; simp [label, cS]
  unfold nblocks
  rw [e, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]

lemma pbox_embed (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (b j : ℕ) (hj : j < b) (hj1 : 1 ≤ j) :
    pbox (embed z) b (fun c => nblocks c = j)
      = ENNReal.ofReal ((b.choose (b - j + 1) : ℝ) * (z ^ (b - j + 1) * (1 - z) ^ (j - 1))) := by
  have w0 : weight (embed z) (some 0) = ENNReal.ofReal z := rfl
  have wn : weight (embed z) none = ENNReal.ofReal (1 - z) := by
    unfold weight
    rw [total_embed, ENNReal.ofReal_sub _ hz.1.le, ENNReal.ofReal_one]
  have ws : ∀ i, i ≠ 0 → weight (embed z) (some i) = 0 := by
    intro i hi; simp [weight, embed, hi]
  have hprob : ∀ S : Finset (Fin b), prob (embed z) (cS S)
      = ENNReal.ofReal z ^ S.card * ENNReal.ofReal (1 - z) ^ (b - S.card) := by
    intro S
    have : ∀ t, weight (embed z) (cS S t)
        = if t ∈ S then ENNReal.ofReal z else ENNReal.ofReal (1 - z) := by
      intro t
      unfold cS
      split_ifs <;> simp [w0, wn]
    unfold prob
    simp only [this]
    rw [prod_ite, prod_const, prod_const, filter_univ_mem, filter_not, filter_univ_mem,
      ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
  have hsupp : ∀ c : Fin b → Option ℕ, c ∉ (univ : Finset (Finset (Fin b))).image cS →
      (if nblocks c = j then prob (embed z) c else 0) = 0 := by
    intro c hc
    have : ∃ t, c t ≠ none ∧ c t ≠ some 0 := by
      by_contra hh
      apply hc
      rw [mem_image]
      refine ⟨univ.filter (fun t => c t = some 0), mem_univ _, ?_⟩
      funext t
      unfold cS
      by_cases h0 : c t = some 0
      · simp [h0]
      · have : c t = none := by
          by_contra hn
          exact hh ⟨t, hn, h0⟩
        simp [this]
    obtain ⟨t, h1, h2⟩ := this
    have : prob (embed z) c = 0 := by
      refine prod_eq_zero (mem_univ t) ?_
      cases hct : c t with
      | none => exact absurd hct h1
      | some i => exact ws i fun e => h2 (by rw [hct, e])
    simp [this]
  unfold pbox
  rw [tsum_eq_sum hsupp, sum_image (cS_inj b).injOn]
  have hterm : ∀ S : Finset (Fin b), (if nblocks (cS S) = j then prob (embed z) (cS S) else 0)
      = if S.card = b - j + 1 then
          ENNReal.ofReal (z ^ (b - j + 1) * (1 - z) ^ (j - 1)) else 0 := by
    intro S
    have hle : S.card ≤ b := by simpa using card_le_univ S
    have hiff : nblocks (cS S) = j ↔ S.card = b - j + 1 := by
      rcases S.eq_empty_or_nonempty with h | h
      · subst h
        rw [nblocks_cS_empty, card_empty]
        omega
      · rw [nblocks_cS S h]
        have := h.card_pos
        omega
    simp only [hiff]
    split_ifs with h
    · rw [hprob, h, show b - (b - j + 1) = j - 1 by omega,
        ENNReal.ofReal_mul (pow_nonneg hz.1.le _), ENNReal.ofReal_pow hz.1.le,
        ENNReal.ofReal_pow (by linarith [hz.2])]
    · rfl
  simp only [hterm]
  rw [← sum_filter, sum_const, univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- `∫ z^l (1-z)^m μ(dz)` -/
noncomputable def mom (μ : Measure ℝ) (l m : ℕ) : ℝ := ∫ z, z ^ l * (1 - z) ^ m ∂μ

lemma Good01.integrable {μ : Measure ℝ} (h : Good01 μ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  haveI := h.finite
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h.supp] with z hz
  exact hC z (Set.Ioo_subset_Icc_self hz)

/-- The rates of the Λ-coalescent: `Q_{b,j} = C(b, b-j+1) ∫ z^{b-j+1} (1-z)^{j-1} μ(dz)`. -/
lemma xiOf_q (μ : Measure ℝ) (h : Good01 μ) (b j : ℕ) (hj : j < b) (hj1 : 1 ≤ j) :
    (xiOf μ h).q b j = (b.choose (b - j + 1) : ℝ) * mom μ (b - j + 1) (j - 1) := by
  have hev : (xiOf μ h).ev b (fun c => nblocks c = j) = ∫⁻ z, ENNReal.ofReal
      ((b.choose (b - j + 1) : ℝ) * (z ^ (b - j + 1) * (1 - z) ^ (j - 1))) ∂μ := by
    rw [xiOf_ev]
    refine lintegral_congr_ae ?_
    filter_upwards [h.supp] with z hz
    exact pbox_embed z hz b j hj hj1
  have hk : (xiOf μ h).kingman = 0 := rfl
  unfold Xi.q mom
  rw [hev, hk, ← integral_eq_lintegral_of_nonneg_ae, integral_const_mul]
  · simp
  · filter_upwards [h.supp] with z hz
    have h1 : 0 ≤ 1 - z := by linarith [hz.2]
    have h0 : 0 ≤ z := hz.1.le
    positivity
  · exact (Continuous.aestronglyMeasurable (by fun_prop))

lemma mom_pos {μ : Measure ℝ} (h : Good01 μ) (hne : μ ≠ 0) (l m : ℕ) : 0 < mom μ l m := by
  have hp : ∀ᵐ z ∂μ, 0 < z ^ l * (1 - z) ^ m := by
    filter_upwards [h.supp] with z hz
    have h1 : 0 < 1 - z := by linarith [hz.2]
    have h0 : 0 < z := hz.1
    positivity
  unfold mom
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ => le_of_lt)
    (h.integrable (by fun_prop))]
  have : Function.support (fun z : ℝ => z ^ l * (1 - z) ^ m) =ᵐ[μ] (Set.univ : Set ℝ) := by
    refine Filter.eventuallyEq_set.2 (hp.mono fun z hz => ?_)
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact hz.ne'
  rw [measure_congr this]
  exact pos_of_ne_zero (by simpa using hne)

/-- `Λ = x² μ` with `μ ≠ 0` lies in 𝒳. -/
lemma xiOf_inClass (μ : Measure ℝ) (h : Good01 μ) (hne : μ ≠ 0) : (xiOf μ h).InClass := by
  intro k hk
  rw [xiOf_q μ h k (k - 1) (by omega) (by omega)]
  have : 0 < k.choose (k - (k - 1) + 1) := Nat.choose_pos (by omega)
  exact mul_pos (by exact_mod_cast this) (mom_pos h hne _ _)

lemma xiOf_pp (μ : Measure ℝ) (h : Good01 μ) (m : ℕ) : (xiOf μ h).pp m = mom μ 2 m := by
  have h1 := (xiOf μ h).q_pair m
  rw [xiOf_q μ h (m + 2) (m + 1) (by omega) (by omega),
    show m + 2 - (m + 1) + 1 = 2 by omega, show m + 1 - 1 = m by omega] at h1
  have : ((m + 2).choose 2 : ℝ) ≠ 0 := by
    have : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  exact (mul_left_cancel₀ this h1).symm

/-- All moments are determined by `h_j = ∫ (1-x)^j Λ(dx) = mom μ 2 j`. -/
lemma mom_expand {μ : Measure ℝ} (h : Good01 μ) (l m : ℕ) :
    mom μ (l + 2) m = ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * (l.choose i) * mom μ 2 (m + i) := by
  have e : ∀ z : ℝ, z ^ (l + 2) * (1 - z) ^ m
      = ∑ i ∈ range (l + 1), ((-1 : ℝ) ^ i * (l.choose i)) * (z ^ 2 * (1 - z) ^ (m + i)) := by
    intro z
    have hz : z ^ l = ∑ i ∈ range (l + 1), (-(1 - z)) ^ i * 1 ^ (l - i) * (l.choose i : ℝ) := by
      rw [← add_pow]
      congr 1
      ring
    rw [pow_add, hz, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  unfold mom
  simp_rw [e]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => integral_const_mul _ _
  · exact fun i _ => h.integrable (by fun_prop)

end XiZeros
