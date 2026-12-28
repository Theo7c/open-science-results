import DHEQ.Defs
import DHEQ.Gauss

/-! Step 8: model (B) has the same expected counts as model (A). -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace DHEQ

variable {κ ρ τ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype τ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ρ] [DecidableEq τ] [DecidableEq ι]

/-- `G ↦ C G`, `C` acting on the first index. -/
noncomputable def lm (ι : Type*) [Fintype ι] (C : Matrix κ ρ ℝ) :
    (ρ → ι → ℝ) →L[ℝ] (κ → ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G j => ∑ l, C j l • G l
      map_add' := fun G H => by funext j; simp [Finset.sum_add_distrib]
      map_smul' := fun r G => by funext j; simp [Finset.smul_sum, smul_comm r] }

omit [DecidableEq κ] [DecidableEq ρ] [DecidableEq ι] in
theorem lm_apply (C : Matrix κ ρ ℝ) (G : ρ → ι → ℝ) (j : κ) (i : ι) :
    lm ι C G j i = ∑ l, C j l * G l i := by
  change (∑ l, C j l • G l) i = _
  simp [Finset.sum_apply]

theorem cf_lm (C : Matrix κ ρ ℝ) (L : StrongDual ℝ (κ → ι → ℝ)) :
    charFunDual ((gam2 ρ ι).map (lm ι C)) L =
      Complex.exp (-((∑ i, (fun j => L (Pi.single j (Pi.single i 1))) ⬝ᵥ (C * Cᵀ) *ᵥ
        (fun j => L (Pi.single j (Pi.single i 1))) : ℝ) : ℂ) / 2) := by
  rw [charFunDual_map, cf_gam2, Finset.sum_comm]
  congr 4
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ l, (L.comp (lm ι C)) (Pi.single l (Pi.single i 1)) =
      ((fun j => L (Pi.single j (Pi.single i 1))) ᵥ* C) l := fun l => by
    have e : lm ι C (Pi.single l (Pi.single i 1)) = ∑ j, C j l • Pi.single j (Pi.single i 1) := by
      funext j i'
      rw [lm_apply, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single l (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
        Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb.symm]) (by simp)]
      simp
    rw [ContinuousLinearMap.comp_apply, e, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [h]
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dotProduct]
  exact Finset.sum_congr rfl fun l _ => sq _

theorem law_left (C : Matrix κ ρ ℝ) (C' : Matrix κ τ ℝ) (h : C * Cᵀ = C' * C'ᵀ) :
    (gam2 ρ ι).map (lm ι C) = (gam2 τ ι).map (lm ι C') := by
  have i1 : IsProbabilityMeasure ((gam2 ρ ι).map (lm ι C)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have i2 : IsProbabilityMeasure ((gam2 τ ι).map (lm ι C')) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact Measure.ext_of_charFunDual (by ext L; rw [cf_lm, cf_lm, h])

variable {N m : ℕ}

/-- `σ (e_i - e_n)`. -/
def Bm (N : ℕ) (σ : ℝ) : Matrix (Fin N) (Fin (N + 1)) ℝ := of fun i j =>
  σ * ((if i.castSucc = j then 1 else 0) - (if Fin.last N = j then 1 else 0))
/-- `σ (1 + c 11ᵀ)`, the symmetric square root of `σ² (1 + 11ᵀ)`. -/
noncomputable def Tm (N : ℕ) (σ : ℝ) : Matrix (Fin N) (Fin N) ℝ := of fun i j =>
  σ * ((if i = j then 1 else 0) + (√((N : ℝ) + 1) + 1)⁻¹)

theorem Bm_Tm (σ : ℝ) : Bm N σ * (Bm N σ)ᵀ = Tm N σ * (Tm N σ)ᵀ := by
  ext i j
  have h1 : (Bm N σ * (Bm N σ)ᵀ) i j = σ ^ 2 * ((if i = j then 1 else 0) + 1) := by
    rw [mul_apply, Fin.sum_univ_castSucc]
    simp only [Bm, transpose_apply, of_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne,
      (Fin.castSucc_lt_last _).ne', if_false, if_true, sub_zero, zero_sub]
    have : ∀ l : Fin N, σ * (if i = l then 1 else 0) * (σ * if j = l then 1 else 0) =
        if i = l then (σ ^ 2 * if j = l then 1 else 0) else 0 := fun l => by
      split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases eq_or_ne i j with h | h
    · subst h; simp; ring
    · simp [h, h.symm, sq]
  have h2 : (Tm N σ * (Tm N σ)ᵀ) i j = σ ^ 2 * ((if i = j then 1 else 0) + 1) := by
    set r := √((N : ℝ) + 1) with hr
    have hr2 : r ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    rw [mul_apply]
    simp only [Tm, transpose_apply, of_apply, ← hr]
    have : ∀ l : Fin N, σ * ((if i = l then 1 else 0) + (r + 1)⁻¹) *
        (σ * ((if j = l then 1 else 0) + (r + 1)⁻¹)) =
        (if i = l then (σ ^ 2 * if j = l then 1 else 0) else 0) +
        (if i = l then σ ^ 2 * (r + 1)⁻¹ else 0) + (if j = l then σ ^ 2 * (r + 1)⁻¹ else 0) +
        σ ^ 2 * (r + 1)⁻¹ ^ 2 := fun l => by
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : (N : ℝ) = r ^ 2 - 1 := by linarith
    rw [hN]
    rcases eq_or_ne i j with h | h
    · subst h; simp only [if_true]; field_simp; ring
    · simp only [h, h.symm, if_false]; field_simp; ring
  rw [h1, h2]

theorem form_lm (T : Matrix (Fin N) (Fin N) ℝ) (β : Coef N m) (x : Fin (N + 1) → ℝ) (i : Fin N) :
    form (lm _ T β) x i = ∑ l, T i l * form β x l := by
  simp only [form, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lm_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem Tm_ker {σ : ℝ} (hσ : σ ≠ 0) (f : Fin N → ℝ) :
    (∀ i, ∑ l, Tm N σ i l * f l = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro h
    set c := (√((N : ℝ) + 1) + 1)⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have h1 : ∀ i, f i + c * ∑ l, f l = 0 := fun i => by
      have h2 := h i
      have : ∀ l, Tm N σ i l * f l = σ * ((if i = l then f l else 0) + c * f l) := fun l => by
        simp only [Tm, of_apply, ← hc]; split_ifs <;> ring
      simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h2
      exact (mul_eq_zero.1 h2).resolve_left hσ
    have h3 : ∑ l, f l = 0 := by
      have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_zero] at this
      have h4 : (1 + N * c) * ∑ l, f l = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left (by positivity)
    intro i; have := h1 i; rwa [h3, mul_zero, add_zero] at this
  · intro h i; simp [h]

theorem lm_inj {σ : ℝ} (hσ : σ ≠ 0) : Function.Injective (lm ι (Tm N σ)) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  funext j i
  refine (Tm_ker hσ fun l => G l i).1 (fun j => ?_) j
  rw [← lm_apply, hG]; rfl

theorem lawPay_eq (a : ℝ) (σ : ℝ≥0) : lawPay N m a σ =
    (gam2 (Fin (N + 1)) (Idx N m)).map fun G i k => a + σ * G i k := by
  have h : (gaussianReal 0 1).map (fun x => a + (σ : ℝ) * x) = gaussianReal a (σ ^ 2) := by
    have : (fun x => a + (σ : ℝ) * x) = (fun x => a + x) ∘ fun x => (σ : ℝ) * x := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp
  have i0 : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x => a + (σ : ℝ) * x)) := by
    rw [h]; infer_instance
  have h1 : (gam (Idx N m)).map (fun x k => a + (σ : ℝ) * x k) =
      Measure.pi fun _ => gaussianReal a (σ ^ 2) := by
    have := Measure.pi_map_pi (μ := fun _ : Idx N m => gaussianReal 0 1)
      (f := fun _ x => a + (σ : ℝ) * x) fun _ => by fun_prop
    rw [h] at this; exact this
  have i1 : IsProbabilityMeasure ((gam (Idx N m)).map (fun x k => a + (σ : ℝ) * x k)) := by
    rw [h1]; infer_instance
  have hc : Continuous fun (x : Idx N m → ℝ) k => a + (σ : ℝ) * x k := by fun_prop
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin (N + 1) => gam (Idx N m))
    (f := fun _ x k => a + (σ : ℝ) * x k) fun _ => hc.measurable.aemeasurable
  rw [h1] at h2; exact h2.symm

/-- A functional of the coefficients which only depends on the zero set has the same expectation
in both models. -/
theorem modelB {F : Coef N m → ℝ≥0∞} (hF : AEMeasurable F (lawA N m))
    (hinv : ∀ β β' : Coef N m, (∀ x, (∀ i, form β x i = 0) ↔ ∀ i, form β' x i = 0) → F β = F β')
    (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    AEMeasurable (fun α => F (diff α)) (lawPay N m a σ) ∧
    ∫⁻ α, F (diff α) ∂lawPay N m a σ = ∫⁻ β, F β ∂lawA N m := by
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have hT : MeasurableEmbedding (lm (Idx N m) (Tm N σ)) :=
    (lm (Idx N m) (Tm N σ)).continuous.measurableEmbedding (lm_inj hs)
  have hFT : ∀ β, F (lm _ (Tm N σ) β) = F β := fun β => hinv _ _ fun x => by
    simp only [form_lm]; exact Tm_ker hs _
  have hlaw := law_left (ι := Idx N m) (Bm N σ) (Tm N σ) (Bm_Tm (σ : ℝ))
  have hF1 : AEMeasurable F ((gam2 (Fin (N + 1)) (Idx N m)).map (lm _ (Bm N σ))) := by
    rw [hlaw, hT.aemeasurable_map_iff]
    exact hF.congr (ae_of_all _ fun β => (hFT β).symm)
  have ha : MeasurableEmbedding
      fun (G : Fin (N + 1) → Idx N m → ℝ) i k => a + (σ : ℝ) * G i k := by
    refine Continuous.measurableEmbedding (by fun_prop) fun G H h => ?_
    funext i k
    have := congrFun (congrFun h i) k
    simpa [hs] using this
  have hd : ∀ G : Fin (N + 1) → Idx N m → ℝ,
      diff (fun i k => a + (σ : ℝ) * G i k) = lm _ (Bm N σ) G := fun G => by
    funext i k
    rw [lm_apply]
    have : ∀ l, Bm N σ i l * G l k = (if i.castSucc = l then (σ : ℝ) * G l k else 0) -
        if Fin.last N = l then (σ : ℝ) * G l k else 0 := fun l => by
      simp only [Bm, of_apply]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, diff]
    ring
  rw [lawPay_eq, ha.aemeasurable_map_iff, ha.lintegral_map]
  simp only [Function.comp_def, hd]
  refine ⟨hF1.comp_measurable (lm _ (Bm N σ)).continuous.measurable, ?_⟩
  rw [← lintegral_map' hF1 (lm _ (Bm N σ)).continuous.measurable.aemeasurable, hlaw,
    hT.lintegral_map]
  simp only [hFT]; rfl

end DHEQ
