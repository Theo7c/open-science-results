import DHEQ.Count
import DHEQ.Parts
import DHEQ.Step7

/-! The Theorem, parts 1 to 4, in models (A) and (B), Step 7, and the exact agreement of the two models (Step 8). -/

open MeasureTheory
open scoped ENNReal NNReal

namespace DHEQ

/-- Parts 1 to 4 of the Theorem for every `n = N + 1 ≥ 2`, in both models. No extra hypothesis. -/
theorem main (N : ℕ) (_hN : 1 ≤ N) : Statement N :=
  ⟨⟨part1 fun d _ hA => (cntA_eq d hA).2, part2 fun d _ hA => (cntA_eq d hA).2,
    part3 fun d _ hA => (cntA_eq d hA).2, part4 fun d _ hA => (eqA_eq d hA).2⟩,
  fun a _ hσ => ⟨part1 fun d _ hA => cntB_eq a hσ d hA, part2 fun d _ hA => cntB_eq a hσ d hA,
    part3 fun d _ hA => cntB_eq a hσ d hA, part4 fun d _ hA => eqB_eq a hσ d hA⟩⟩

/-- Step 7: the density at `0⁺`, and no density bound uniform in `t`; both models. -/
theorem main_step7 (N : ℕ) (hN : 1 ≤ N) : Step7 N (cntA N) ∧
    ∀ (a : ℝ) (σ : ℝ≥0), σ ≠ 0 → Step7 N (cntB N a σ) :=
  ⟨step7 hN fun d _ hA => (cntA_eq d hA).2, fun a _ hσ => step7 hN fun d _ hA => cntB_eq a hσ d hA⟩

/-- Same law of the number of points: the counting functional of `S β ∩ A`, `S` depending only on the
common zeros, has the same distribution in models (A) and (B). -/
theorem law_agree {N m : ℕ} {F : Coef N m → ℝ≥0∞} (hF : AEMeasurable F (lawA N m))
    (hinv : ∀ β β' : Coef N m, (∀ x, (∀ i, form β x i = 0) ↔ ∀ i, form β' x i = 0) → F β = F β')
    (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    (lawPay N m a σ).map (fun α => F (diff α)) = (lawA N m).map F := by
  ext S hS
  have hi : Measurable (S.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map' hi.aemeasurable (modelB hF hinv a hσ).1, lintegral_map' hi.aemeasurable hF]
  exact (modelB (F := fun β => S.indicator 1 (F β)) (hi.comp_aemeasurable hF)
    (fun β β' h => by simp only [hinv β β' h]) a hσ).2

/-- Step 8: models (A) and (B) agree exactly, for every `a` and every `σ ≠ 0`. For every Borel `A`
the expected number and the whole distribution of the number of zeros `t ∈ A`, and of equilibria
`x ∈ A`, are the same. More generally every quantity which depends only on the set of zeros (or
of equilibria) has the same expectation. In particular the constants of parts 2 and 3 do not depend
on `a` and `σ`. -/
theorem models_agree (N d : ℕ) (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    (∀ A, MeasurableSet A → cntB N a σ d A = cntA N d A ∧
      (lawPay N (d - 1) a σ).map (fun α => ((zeros (diff α) ∩ A).encard : ℝ≥0∞)) =
        (lawA N (d - 1)).map fun β => ((zeros β ∩ A).encard : ℝ≥0∞)) ∧
    (∀ A, MeasurableSet A → eqB N a σ d A = eqA N d A ∧
      (lawPay N (d - 1) a σ).map (fun α => ((equilibria (diff α) ∩ A).encard : ℝ≥0∞)) =
        (lawA N (d - 1)).map fun β => ((equilibria β ∩ A).encard : ℝ≥0∞)) ∧
    (∀ F : Set (Fin N → ℝ) → ℝ≥0∞, AEMeasurable (fun β => F (zeros β)) (lawA N (d - 1)) →
      ∫⁻ α, F (zeros (diff α)) ∂lawPay N (d - 1) a σ = ∫⁻ β, F (zeros β) ∂lawA N (d - 1)) ∧
    ∀ F : Set (Fin (N + 1) → ℝ) → ℝ≥0∞,
      AEMeasurable (fun β => F (equilibria β)) (lawA N (d - 1)) →
      ∫⁻ α, F (equilibria (diff α)) ∂lawPay N (d - 1) a σ =
        ∫⁻ β, F (equilibria β) ∂lawA N (d - 1) := by
  have hz : ∀ β β' : Coef N (d - 1),
      (∀ x, (∀ i, form β x i = 0) ↔ ∀ i, form β' x i = 0) → zeros β = zeros β' :=
    fun β β' h => by ext t; exact and_congr_right fun _ => h _
  have he : ∀ β β' : Coef N (d - 1),
      (∀ x, (∀ i, form β x i = 0) ↔ ∀ i, form β' x i = 0) → equilibria β = equilibria β' :=
    fun β β' h => by ext t; exact and_congr_right fun _ => h _
  refine ⟨fun A hA => ⟨(cntB_eq a hσ d hA).trans (cntA_eq d hA).2.symm,
      law_agree (cntA_eq d hA).1 (fun β β' h => by simp only [hz β β' h]) a hσ⟩,
    fun A hA => ⟨(eqB_eq a hσ d hA).trans (eqA_eq d hA).2.symm,
      law_agree (eqA_eq d hA).1 (fun β β' h => by simp only [he β β' h]) a hσ⟩,
    fun F hF => (modelB hF (fun β β' h => by simp only [hz β β' h]) a hσ).2,
    fun F hF => (modelB hF (fun β β' h => by simp only [he β β' h]) a hσ).2⟩

end DHEQ

#print axioms DHEQ.main
#print axioms DHEQ.main_step7
#print axioms DHEQ.models_agree
#print axioms DHEQ.equilibria_eq_image
