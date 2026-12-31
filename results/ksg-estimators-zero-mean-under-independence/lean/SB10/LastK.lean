import SB10.NoTies

/-!
# PROOF.md 6a: at `k = N - 1` both estimators are zero on every tie-free sample

So "both means are zero" does not force independence at `k = N - 1`. The concrete dependent law used
here is the equal mixture of the uniform laws on `[0,1]²` and `[1,2]²` (PROOF.md gives a Gaussian
pair as its example; that particular law is not formalised).
-/

namespace SB10

open Finset Equiv MeasureTheory

variable {n : ℕ}

section sample
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Both one-sample estimates vanish at `k = n = N - 1` on a sample satisfying Assumption T. -/
theorem lastK_zero (hn : 1 ≤ n) (x : Fin (n + 1) → E) (y : Fin (n + 1) → F) (h : NoTies x y) :
    ksg1 n x y = 0 ∧ ksg2 n x y = 0 := by
  -- the facts about one centre
  have key : ∀ i, (psi (nX n (dist' x i) (dist' y i) + 1) + psi (nY n (dist' x i) (dist' y i) + 1)
        = psi n + psi (n + 1))
      ∧ mX n (dist' x i) (dist' y i) = n ∧ mY n (dist' x i) (dist' y i) = n := by
    intro i
    set a := dist' x i with ha
    set b := dist' y i with hb
    have hab : Function.Injective (Sum.elim a b) := h i
    set e := kth n (joint a b) with he
    have hle : ∀ j, joint a b j ≤ e := by
      have h1 : n ≤ #{j | joint a b j ≤ e} := (kth_le_iff hn le_rfl _ _).1 le_rfl
      have h2 : ({j | joint a b j ≤ e} : Finset (Fin n)) = univ :=
        eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h1))
      intro j
      exact (mem_filter.1 (eq_univ_iff_forall.1 h2 j)).2
    have hnbrs : nbrs n a b = univ := filter_true_of_mem fun j _ => hle j
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have hmX : mX n a b = n := by
      unfold mX
      rw [hnbrs, filter_true_of_mem, card_univ, Fintype.card_fin]
      intro j _
      rw [maxOn, dite_eq_left hne]
      exact le_sup' a (mem_univ j)
    have hmY : mY n a b = n := by
      unfold mY
      rw [hnbrs, filter_true_of_mem, card_univ, Fintype.card_fin]
      intro j _
      rw [maxOn, dite_eq_left hne]
      exact le_sup' b (mem_univ j)
    refine ⟨?_, hmX, hmY⟩
    -- one count is `n` and the other `n - 1`
    have other : ∀ (c d : Fin n → ℝ), Function.Injective (Sum.elim c d) →
        (∀ j, c j ≤ e) → (∀ j, d j ≤ e) → ∀ p, c p = e →
        #{j | c j < e} + 1 = n ∧ #{j | d j < e} = n := by
      intro c d hcd hc hd p hp
      have hcp : ({j | c j < e} : Finset (Fin n)) = univ.erase p := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro hj rfl
          exact absurd hp hj.ne
        · intro hj
          refine lt_of_le_of_ne (hc j) fun hje => hj ?_
          exact Sum.inl_injective (hcd (by simp [hje, hp]))
      have hdp : ({j | d j < e} : Finset (Fin n)) = univ := by
        refine filter_true_of_mem fun j _ => lt_of_le_of_ne (hd j) fun hje => ?_
        have : (Sum.inl p : Fin n ⊕ Fin n) = Sum.inr j := hcd (by simp [hje, hp])
        exact Sum.inl_ne_inr this
      rw [hcp, hdp, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
      omega
    obtain ⟨p, hp⟩ := exists_eq_kth hn le_rfl (joint a b)
    rw [← he] at hp
    have haj : ∀ j, a j ≤ e := fun j => le_trans (le_max_left _ _) (hle j)
    have hbj : ∀ j, b j ≤ e := fun j => le_trans (le_max_right _ _) (hle j)
    have hX : nX n a b = #{j | a j < e} := rfl
    have hY : nY n a b = #{j | b j < e} := rfl
    rcases max_choice (a p) (b p) with hc | hc <;> rw [joint, hc] at hp
    · obtain ⟨h1, h2⟩ := other a b hab haj hbj p hp
      rw [hX, hY, h1, h2]
    · have hba : Function.Injective (Sum.elim b a) := by
        have : Sum.elim b a = Sum.elim a b ∘ Sum.swap := by
          funext s; cases s <;> rfl
        rw [this]; exact hab.comp Sum.swap_leftInverse.injective
      obtain ⟨h1, h2⟩ := other b a hba hbj haj p hp
      rw [hX, hY, h1, h2, add_comm]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · unfold ksg1
    rw [sum_congr rfl fun i _ => (key i).1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · unfold ksg2
    have : ∀ i : Fin (n + 1), psi (mX n (dist' x i) (dist' y i))
        + psi (mY n (dist' x i) (dist' y i)) = psi n + psi n := fun i => by
      rw [(key i).2.1, (key i).2.2]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrec : psi (n + 1) = psi n + 1 / (n : ℝ) := by
      rw [psi_succ, psi_pos hn]
      have : H n = H (n - 1) + 1 / (n : ℝ) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        unfold H
        rw [sum_range_succ, Nat.add_sub_cancel]
        push_cast
        rw [one_div]
      rw [this]; ring
    rw [hrec]
    push_cast
    field_simp
    ring

end sample

section law
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E] [MeasurableSpace F]

/-- **PROOF.md 6a.** For any joint law `ρ` of `(X, Y)` (independent or not) under which the sample
satisfies Assumption T, both estimators at `k = N - 1` are integrable with mean zero. -/
theorem lastK_mean_zero (hn : 1 ≤ n) (ρ : Measure (E × F))
    (hT : ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => ρ),
      NoTies (fun i => (s i).1) fun i => (s i).2) :
    (Integrable (fun s => ksg1 n (fun i => (s i).1) fun i => (s i).2)
        (Measure.pi fun _ : Fin (n + 1) => ρ) ∧
      ∫ s, ksg1 n (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = 0) ∧
    (Integrable (fun s => ksg2 n (fun i => (s i).1) fun i => (s i).2)
        (Measure.pi fun _ : Fin (n + 1) => ρ) ∧
      ∫ s, ksg2 n (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = 0) := by
  have h1 : (fun s : Fin (n + 1) → E × F => ksg1 n (fun i => (s i).1) fun i => (s i).2)
      =ᵐ[Measure.pi fun _ : Fin (n + 1) => ρ] fun _ => 0 := by
    filter_upwards [hT] with s hs
    exact (lastK_zero hn _ _ hs).1
  have h2 : (fun s : Fin (n + 1) → E × F => ksg2 n (fun i => (s i).1) fun i => (s i).2)
      =ᵐ[Measure.pi fun _ : Fin (n + 1) => ρ] fun _ => 0 := by
    filter_upwards [hT] with s hs
    exact (lastK_zero hn _ _ hs).2
  exact ⟨⟨(integrable_zero _ _ _).congr h1.symm, by rw [integral_congr_ae h1, integral_zero]⟩,
    (integrable_zero _ _ _).congr h2.symm, by rw [integral_congr_ae h2, integral_zero]⟩

end law

/-! ## A dependent law with a density -/

/-- Uniform law on `[1, 2]`. -/
noncomputable def unif' : Measure ℝ := volume.restrict (Set.Icc 1 2)

instance : IsProbabilityMeasure unif' := ⟨by simp [unif']; norm_num⟩

/-- The equal mixture of the uniform laws on `[0,1]²` and `[1,2]²`. -/
noncomputable def twoSquares : Measure (ℝ × ℝ) :=
  (2⁻¹ : ENNReal) • unif.prod unif + (2⁻¹ : ENNReal) • unif'.prod unif'

instance : IsProbabilityMeasure twoSquares :=
  ⟨by simp [twoSquares, ENNReal.inv_two_add_inv_two]⟩

/-- Each of its two marginals. -/
noncomputable def halfHalf : Measure ℝ := (2⁻¹ : ENNReal) • unif + (2⁻¹ : ENNReal) • unif'

instance : IsProbabilityMeasure halfHalf := ⟨by simp [halfHalf, ENNReal.inv_two_add_inv_two]⟩

lemma twoSquares_fst : twoSquares.map Prod.fst = halfHalf := by
  rw [twoSquares, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, Measure.map_fst_prod]
  simp [halfHalf]

lemma twoSquares_snd : twoSquares.map Prod.snd = halfHalf := by
  rw [twoSquares, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, Measure.map_snd_prod]
  simp [halfHalf]

/-- `X` and `Y` are dependent under `twoSquares`. -/
theorem twoSquares_dependent :
    twoSquares ≠ (twoSquares.map Prod.fst).prod (twoSquares.map Prod.snd) := by
  rw [twoSquares_fst, twoSquares_snd]
  intro h
  set s : Set ℝ := Set.Ico 0 1 with hs
  set t : Set ℝ := Set.Ioc 1 2 with ht
  have u1 : unif s = 1 := by
    rw [unif, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 Set.Ico_subset_Icc_self, Real.volume_Ico]
    norm_num
  have u2 : unif t = 0 := by
    rw [unif, Measure.restrict_apply measurableSet_Ioc]
    have : t ∩ Set.Icc 0 1 = ∅ := by
      ext z
      simp only [ht, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 _ h3
      linarith [h1.1]
    rw [this, measure_empty]
  have v1 : unif' s = 0 := by
    rw [unif', Measure.restrict_apply measurableSet_Ico]
    have : s ∩ Set.Icc 1 2 = ∅ := by
      ext z
      simp only [hs, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      linarith [h1.2]
    rw [this, measure_empty]
  have v2 : unif' t = 1 := by
    rw [unif', Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.2 Set.Ioc_subset_Icc_self, Real.volume_Ioc]
    norm_num
  have l : twoSquares (s ×ˢ t) = 0 := by
    simp [twoSquares, Measure.prod_prod, u2, v1]
  have r : (halfHalf.prod halfHalf) (s ×ˢ t) = 2⁻¹ * 2⁻¹ := by
    rw [Measure.prod_prod]
    simp [halfHalf, u1, u2, v1, v2]
  rw [h, r] at l
  simp at l

lemma nullSpheres_halfHalf : NullSpheres halfHalf := by
  refine nullSpheres_of_density halfHalf volume ?_
  have h1 : unif ≪ (volume : Measure ℝ) := unif_ac
  have h2 : unif' ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  exact Measure.AbsolutelyContinuous.add_left (h1.smul_left _) (h2.smul_left _)

lemma twoSquares_le : twoSquares ≤ (2 : ENNReal) • halfHalf.prod halfHalf := by
  have e : halfHalf.prod halfHalf
      = (2⁻¹ * 2⁻¹ : ENNReal) • (unif.prod unif + unif.prod unif' + unif'.prod unif
          + unif'.prod unif') := by
    unfold halfHalf
    rw [← smul_add, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.add_prod,
      Measure.prod_add, Measure.prod_add, ← add_assoc]
  have c : (2 : ENNReal) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [e, smul_smul, c, twoSquares, ← smul_add]
  refine Measure.le_iff.2 fun s _ => ?_
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  have a : unif.prod unif s
      ≤ unif.prod unif s + unif.prod unif' s + unif'.prod unif s :=
    le_trans le_self_add le_self_add
  exact mul_le_mul' le_rfl (add_le_add a le_rfl)

/-- A product of `m` copies keeps absolute continuity. -/
lemma pi_const_ac {G : Type*} [MeasurableSpace G] (ρ τ : Measure G) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure τ] (h : ρ ≪ τ) (m : ℕ) :
    (Measure.pi fun _ : Fin m => ρ) ≪ Measure.pi fun _ : Fin m => τ := by
  induction m with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ m ih =>
    have e1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0).symm
    have e2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => τ) 0).symm
    rw [← e1.map_eq, ← e2.map_eq]
    exact (h.prod ih).map e1.measurable

/-- Assumption T holds for samples from `twoSquares`. -/
theorem ae_noTies_twoSquares :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (n + 1) => twoSquares),
      NoTies (fun i => (s i).1) fun i => (s i).2 := by
  have hac : twoSquares ≪ halfHalf.prod halfHalf :=
    (Measure.absolutelyContinuous_of_le twoSquares_le).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  exact (pi_const_ac _ _ hac _).ae_le
    (ae_noTies_of_nullSpheres halfHalf halfHalf nullSpheres_halfHalf nullSpheres_halfHalf)

/-- **The literal "only if" is false at `k = N - 1`, for every `N ≥ 2` and both estimators at
once:** a dependent law (with a density) under which both means are zero. -/
theorem lastK_counterexample (hn : 1 ≤ n) :
    ∃ ρ : Measure (ℝ × ℝ), IsProbabilityMeasure ρ ∧ ρ ≪ volume ∧
      ρ ≠ (ρ.map Prod.fst).prod (ρ.map Prod.snd) ∧
      (∫ s, ksg1 n (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = 0) ∧
      ∫ s, ksg2 n (fun i => (s i).1) (fun i => (s i).2) ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = 0 := by
  have h := lastK_mean_zero hn twoSquares ae_noTies_twoSquares
  refine ⟨twoSquares, inferInstance, ?_, twoSquares_dependent, h.1.2, h.2.2⟩
  rw [Measure.volume_eq_prod]
  have h1 : unif ≪ (volume : Measure ℝ) := unif_ac
  have h2 : unif' ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  exact Measure.AbsolutelyContinuous.add_left ((h1.prod h1).smul_left _)
    ((h2.prod h2).smul_left _)

end SB10
