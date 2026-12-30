import SB10.Independent

/-!
# The hypotheses are not vacuous: null spheres, and densities, give no ties
-/

namespace SB10

open Finset Equiv MeasureTheory Metric

variable {n : ℕ}

section
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- Null spheres: for almost every centre, every sphere round it has probability zero. -/
def NullSpheres : Prop := ∀ᵐ c ∂μ, ∀ r : ℝ, μ (sphere c r) = 0

/-- Given all the other points, the distance from point `q` to point `i` almost surely avoids any
value determined by those other points. -/
lemma ae_dist_ne (hμ : NullSpheres μ) {i q : Fin (n + 1)} (hq : q ≠ i)
    (g : (Fin n → G) → ℝ) (hg : Measurable g) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 1) => μ), ‖x q - x i‖ ≠ g (q.removeNth x) := by
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hq)
  set S : Set (G × (Fin n → G)) := {z | ‖z.1 - z.2 i'‖ = g z.2} with hS
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun (f := fun z : G × (Fin n → G) => ‖z.1 - z.2 i'‖)
      (g := fun z : G × (Fin n → G) => g z.2) (by fun_prop) (hg.comp measurable_snd)
  have h0 : (μ.prod (Measure.pi fun _ : Fin n => μ)) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have := (measurePreserving_eval (fun _ : Fin n => μ) i').quasiMeasurePreserving.ae hμ
    filter_upwards [this] with w hw
    have : (fun t => (t, w)) ⁻¹' S = sphere (w i') (g w) := by
      ext t; simp [hS, dist_eq_norm]
    rw [this]; exact hw _
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) q
  have hn : ∀ᵐ z ∂(μ.prod (Measure.pi fun _ : Fin n => μ)), z ∉ S :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [mp.quasiMeasurePreserving.ae hn] with x hx
  intro h
  apply hx
  change ‖x q - (q.removeNth x) i'‖ = g (q.removeNth x)
  rw [Fin.removeNth_apply, hi']
  exact h

lemma ae_dist'_injective (hμ : NullSpheres μ) (i : Fin (n + 1)) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 1) => μ), Function.Injective (dist' x i) := by
  have : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 1) => μ),
      ∀ j l : Fin n, j ≠ l → dist' x i j ≠ dist' x i l := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro l
    by_cases h : j = l
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    set q := i.succAbove j with hq
    have hqi : q ≠ i := Fin.succAbove_ne _ _
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hqi)
    have hql : i.succAbove l ≠ q := fun e => h (Fin.succAbove_right_injective e.symm)
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hql
    filter_upwards [ae_dist_ne μ hμ hqi (fun w => ‖w l' - w i'‖)
      ((measurable_pi_apply l').sub (measurable_pi_apply i')).norm] with x hx
    intro _
    simpa [dist', Fin.removeNth_apply, hi', hl', ← hq] using hx
  filter_upwards [this] with x hx j l h
  by_contra hne
  exact hx j l hne h

lemma ae_dist'_ne_const (hμ : NullSpheres μ) (i : Fin (n + 1)) (j : Fin n) (r : ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 1) => μ), dist' x i j ≠ r :=
  ae_dist_ne μ hμ (Fin.succAbove_ne i j) (fun _ => r) measurable_const

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Independence and null spheres give Assumption T. -/
theorem ae_noTies_of_nullSpheres (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : NullSpheres μ) (hν : NullSpheres ν) :
    ∀ᵐ s ∂(sampleLaw n μ ν), NoTies (fun i => (s i).1) fun i => (s i).2 := by
  have hQ : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
      NoTies p.1 p.2 := by
    unfold NoTies
    rw [ae_all_iff]
    intro i
    have hx : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
        Function.Injective (dist' p.1 i) :=
      (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : Fin (n + 1) => μ)
        (ν := Measure.pi fun _ : Fin (n + 1) => ν)).ae (ae_dist'_injective μ hμ i)
    have hy : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
        Function.Injective (dist' p.2 i) :=
      (Measure.quasiMeasurePreserving_snd (μ := Measure.pi fun _ : Fin (n + 1) => μ)
        (ν := Measure.pi fun _ : Fin (n + 1) => ν)).ae (ae_dist'_injective ν hν i)
    have hxy : ∀ᵐ p ∂((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν)),
        ∀ j l : Fin n, dist' p.1 i j ≠ dist' p.2 i l := by
      rw [ae_all_iff]
      intro j
      rw [ae_all_iff]
      intro l
      have hm : MeasurableSet {p : (Fin (n + 1) → E) × (Fin (n + 1) → F) |
          dist' p.1 i j = dist' p.2 i l} :=
        measurableSet_eq_fun (measurable_dist'_fst i j) (measurable_dist'_snd i l)
      have h0 : ((Measure.pi fun _ : Fin (n + 1) => μ).prod (Measure.pi fun _ => ν))
          {p | dist' p.1 i j = dist' p.2 i l} = 0 := by
        rw [Measure.prod_apply_symm hm]
        refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_)
        have := ae_dist'_ne_const μ hμ i j (dist' y i l)
        rw [ae_iff] at this
        simpa using this
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hx, hy, hxy] with p h1 h2 h3
    exact Function.Injective.sumElim h1 h2 h3
  exact (split_sample μ ν).quasiMeasurePreserving.ae hQ

/-- A density (with respect to any additive Haar measure, e.g. Lebesgue) gives null spheres. -/
lemma nullSpheres_of_density {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] [Nontrivial G]
    (μ lam : Measure G) [lam.IsAddHaarMeasure] (h : μ ≪ lam) : NullSpheres μ :=
  Filter.Eventually.of_forall fun c r => h (Measure.addHaar_sphere lam c r)

/-- **Theorem 1 as stated in the paper's main setting:** `X` and `Y` independent with densities on
nontrivial finite-dimensional normed spaces (any norms). Both estimators are integrable and have
mean exactly zero, for every `N = n + 1 ≥ 2` and `1 ≤ k ≤ N - 1`. -/
theorem theorem1_densities [Nontrivial E] [Nontrivial F] (μ lamE : Measure E) (ν lamF : Measure F)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [lamE.IsAddHaarMeasure]
    [lamF.IsAddHaarMeasure] (hμ : μ ≪ lamE) (hν : ν ≪ lamF) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Integrable (fun s => ksg1 k (fun i => (s i).1) fun i => (s i).2) (sampleLaw n μ ν) ∧
      ∫ s, ksg1 k (fun i => (s i).1) (fun i => (s i).2) ∂(sampleLaw n μ ν) = 0) ∧
    (Integrable (fun s => ksg2 k (fun i => (s i).1) fun i => (s i).2) (sampleLaw n μ ν) ∧
      ∫ s, ksg2 k (fun i => (s i).1) (fun i => (s i).2) ∂(sampleLaw n μ ν) = 0) := by
  have hT := ae_noTies_of_nullSpheres (n := n) μ ν (nullSpheres_of_density μ lamE hμ)
    (nullSpheres_of_density ν lamF hν)
  exact ⟨theorem1_first μ ν hk hkn hT, theorem1_second μ ν hk hkn hT⟩

/-! ## A concrete instance -/

/-- Uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma unif_ac : unif ≪ (volume : Measure ℝ) := Measure.absolutelyContinuous_of_le
  Measure.restrict_le_self

/-- Assumption T holds for independent uniform variables, so Theorem 1 is not vacuous. -/
example : ∀ᵐ s ∂(sampleLaw n unif unif), NoTies (fun i => (s i).1) fun i => (s i).2 :=
  ae_noTies_of_nullSpheres unif unif (nullSpheres_of_density _ volume unif_ac)
    (nullSpheres_of_density _ volume unif_ac)

/-- The hypothesis of Corollary 2 is satisfiable for every `N`. -/
theorem exists_noTiesCross : ∃ x y : Fin (n + 1) → ℝ, NoTiesCross x y := by
  have h := ae_noTiesCross (n := n) unif unif
    (ae_noTies_of_nullSpheres unif unif (nullSpheres_of_density _ volume unif_ac)
      (nullSpheres_of_density _ volume unif_ac))
  obtain ⟨p, hp⟩ := h.exists
  exact ⟨p.1, p.2, hp⟩

end SB10
