import DHEQ.Freq
import DHEQ.ModelB

/-! The expected counts as integrals over `ℝ^N`, in both models. -/

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace DHEQ

variable {N m : ℕ}

theorem ex_inj : Function.Injective (ex (N := N)) := Function.LeftInverse.injective lg_ex
theorem xz_inj : Function.Injective (xz (N := N)) := fun z z' h =>
  fr_inj (funext fun i => congrFun h i.castSucc)

theorem zeros_enc (β : Coef N m) (A : Set (Fin N → ℝ)) :
    (zeros β ∩ A).encard = (ex ⁻¹' A ∩ Zz β).encard := by
  rw [← ex_inj.encard_image (ex ⁻¹' A ∩ Zz β)]
  congr 1
  ext t; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨lg t, ⟨by simpa [ex_lg h1] using h3, by simpa [Zz, ex_lg h1] using h2⟩, ex_lg h1⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨ex_mem z, h2⟩, h1⟩

theorem form_hom (β : Coef N m) (r : ℝ) (x : Fin (N + 1) → ℝ) (i : Fin N) :
    form β (fun j => r * x j) i = r ^ m * form β x i := by
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, idx_sum' k]
  ring

theorem form_xz (β : Coef N m) (z : Fin N → ℝ) (i : Fin N) :
    form β (xz z) i = (TT z)⁻¹ ^ m * form β (ext (ex z)) i := by
  rw [← form_hom]
  congr 1; funext j
  rw [xz, div_eq_inv_mul]; congr 1
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [zz, ext]
  · simp [zz, ext, ex]

theorem eq_enc (β : Coef N m) (A : Set (Fin (N + 1) → ℝ)) :
    (equilibria β ∩ A).encard = (xz ⁻¹' A ∩ Zz β).encard := by
  have h0 : ∀ z : Fin N → ℝ, (∀ i, form β (xz z) i = 0) ↔ z ∈ Zz β := fun z => by
    refine forall_congr' fun i => ?_
    rw [form_xz, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero (TT_pos z).ne'))]
  rw [← xz_inj.encard_image (xz ⁻¹' A ∩ Zz β)]
  congr 1
  ext x; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨_, ⟨?_, (h0 _).1 ?_⟩, xz_surj h1⟩
    · rw [Set.mem_preimage, xz_surj h1]; exact h3
    · rw [xz_surj h1]; exact h2
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨xz_mem z, (h0 z).2 h2⟩, h1⟩

/-- Internal equilibria are the images of the zeros under `t ↦ (t₁,…,t_N,1)/(1+t₁+…+t_N)`. -/
theorem equilibria_eq_image (β : Coef N m) :
    equilibria β = (fun t j => ext t j / (1 + ∑ i, t i)) '' zeros β := by
  have hS : ∀ t ∈ orth N, 0 < 1 + ∑ i, t i := fun t ht => by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht i).le
    linarith
  have hf : ∀ (x : Fin (N + 1) → ℝ) (r : ℝ) i, form β (fun j => x j / r) i =
      r⁻¹ ^ m * form β x i := fun x r i => by
    rw [← form_hom]; congr 1; funext j; rw [div_eq_inv_mul]
  ext x; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h0 := h1 (Fin.last N)
    rw [Fin.sum_univ_castSucc] at h2
    have hT : 1 + ∑ i : Fin N, x i.castSucc / x (Fin.last N) = 1 / x (Fin.last N) := by
      rw [← Finset.sum_div]; field_simp; linarith
    have he : ext (fun i : Fin N => x i.castSucc / x (Fin.last N)) =
        fun j => x j / x (Fin.last N) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [ext, h0.ne']
      · simp [ext]
    refine ⟨fun i => x i.castSucc / x (Fin.last N), ⟨fun i => div_pos (h1 _) h0, fun i => ?_⟩, ?_⟩
    · rw [he, hf, h3, mul_zero]
    · funext j
      simp only [he, hT]; field_simp
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have h0 := hS t h1
    refine ⟨⟨fun j => div_pos ?_ h0, ?_⟩, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [ext]
      · simpa [ext] using h1 i
    · rw [← Finset.sum_div, Fin.sum_univ_castSucc]
      simp only [ext, Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_comm, div_self h0.ne']
    · simp only [hf, h2, mul_zero]

theorem cntA_eq (d : ℕ) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    AEMeasurable (fun β : Coef N (d - 1) => ((zeros β ∩ A).encard : ℝ≥0∞)) (lawA N (d - 1)) ∧
    cntA N d A = ∫⁻ z in ex ⁻¹' A, dz N d z := by
  simp only [cntA, zeros_enc]
  exact kac_z (ex_cont.measurable hA)

theorem eqA_eq (d : ℕ) {A : Set (Fin (N + 1) → ℝ)} (hA : MeasurableSet A) :
    AEMeasurable (fun β : Coef N (d - 1) => ((equilibria β ∩ A).encard : ℝ≥0∞)) (lawA N (d - 1)) ∧
    eqA N d A = ∫⁻ z in xz ⁻¹' A, dz N d z := by
  simp only [eqA, eq_enc]
  exact kac_z (xz_meas hA)

theorem cntB_eq (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (d : ℕ) {A : Set (Fin N → ℝ)}
    (hA : MeasurableSet A) : cntB N a σ d A = ∫⁻ z in ex ⁻¹' A, dz N d z := by
  rw [← (cntA_eq d hA).2]
  refine (modelB (cntA_eq d hA).1 (fun β β' h => ?_) a hσ).2
  have : zeros β = zeros β' := by ext t; exact and_congr_right fun _ => h _
  rw [this]

theorem eqB_eq (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (d : ℕ) {A : Set (Fin (N + 1) → ℝ)}
    (hA : MeasurableSet A) : eqB N a σ d A = ∫⁻ z in xz ⁻¹' A, dz N d z := by
  rw [← (eqA_eq d hA).2]
  refine (modelB (eqA_eq d hA).1 (fun β β' h => ?_) a hσ).2
  have : equilibria β = equilibria β' := by ext t; exact and_congr_right fun _ => h _
  rw [this]

end DHEQ
