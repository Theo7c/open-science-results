import DHEQ.Weights
import DHEQ.Kac
import DHEQ.Kappa

/-! Step 0: the zero-counting formula for model (A), in the variables `z = 2 log t`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace DHEQ

variable {N : ℕ}

/-- `t = e^{z/2}`. -/
noncomputable def ex (z : Fin N → ℝ) : Fin N → ℝ := fun i => Real.exp (z i / 2)

/-- Zeros in the `z` variables. -/
def Zz {m : ℕ} (β : Coef N m) : Set (Fin N → ℝ) := {z | ∀ i, form β (ext (ex z)) i = 0}

abbrev Kp (N m : ℕ) : Type := {k : Idx N m // ¬ k = k0 N m}

theorem form_ex {m : ℕ} (β : Coef N m) (z : Fin N → ℝ) (i : Fin N) :
    form β (ext (ex z)) i = ∑ k, β i k * ft (ak (N := N) (m := m)) ck z k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : √(ck k) = (Nat.multinomial Finset.univ k.1 : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have h2 : Real.exp (ak k ⬝ᵥ z / 2) = ∏ j, ext (ex z) j ^ k.1 j := by
    rw [Fin.prod_univ_castSucc]
    simp only [ext, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one, ex, ← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    simp only [dotProduct, ak, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ft, h1, h2, mul_assoc]

theorem ft_k0 (m : ℕ) (z : Fin N → ℝ) : ft (ak (N := N) (m := m)) ck z (k0 N m) = 1 := by
  simp [ft, ak_k0, ck_k0]

/-- Splitting off the coefficient of `x_n^m`. -/
def spl {m : ℕ} (β : Coef N m) : (Fin N → ℝ) × (Fin N → Kp N m → ℝ) :=
  (fun i => β i (k0 N m), fun i k => β i k.1)

theorem one_mp {ι : Type*} [i1 : Fintype ι] [Unique ι] :
    MeasurePreserving (fun f : ι → ℝ => f default) (Measure.pi fun _ => gaussianReal 0 1)
      (gaussianReal 0 1) := by
  have h := measurePreserving_funUnique (gaussianReal 0 1) ι
  have e : i1 = Unique.fintype := Subsingleton.elim _ _
  subst e; exact h

theorem spl_mp (m : ℕ) : MeasurePreserving (spl (N := N) (m := m)) (lawA N m)
    ((gam (Fin N)).prod (gam2 (Fin N) (Kp N m))) := by
  have h1 : MeasurePreserving (fun b : Idx N m → ℝ => (b (k0 N m), fun k : Kp N m => b k.1))
      (gam (Idx N m)) ((gaussianReal 0 1).prod (gam (Kp N m))) := by
    have a := measurePreserving_piEquivPiSubtypeProd (fun _ : Idx N m => gaussianReal 0 1)
      (fun k => k = k0 N m)
    exact ((one_mp (i1 := Subtype.fintype fun k => k = k0 N m)).prod
      (MeasurePreserving.id (gam (Kp N m)))).comp a
  have h2 := measurePreserving_pi (fun _ : Fin N => gam (Idx N m))
    (fun _ : Fin N => (gaussianReal 0 1).prod (gam (Kp N m))) (fun _ => h1)
  have h3 := measurePreserving_arrowProdEquivProdArrow ℝ (Kp N m → ℝ) (Fin N)
    (fun _ => gaussianReal 0 1) (fun _ => gam (Kp N m))
  exact h3.comp h2

theorem Zr_spl {m : ℕ} (β : Coef N m) :
    Zr (fun k : Kp N m => ak k.1) (fun k => ck k.1) (spl β).1 (spl β).2 = Zz β := by
  ext z
  simp only [Zr, Zz, Set.mem_setOf_eq, form_ex]
  refine forall_congr' fun i => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (k0 N m), ft_k0, mul_one]
  rfl

theorem ft_sq {m : ℕ} (k : Idx N m) (z : Fin N → ℝ) :
    ft (ak (N := N) (m := m)) ck z k ^ 2 = Wt ak ck k z := by
  rw [ft, mul_pow, Real.sq_sqrt (ck_pos k).le, ← Real.exp_nat_mul, Wt]
  congr 2; push_cast; ring

theorem kac_z {m : ℕ} {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    AEMeasurable (fun β : Coef N m => ((A ∩ Zz β).encard : ℝ≥0∞)) (lawA N m) ∧
    ∫⁻ β, ((A ∩ Zz β).encard : ℝ≥0∞) ∂lawA N m =
      ∫⁻ z in A, ENNReal.ofReal (kap N / 2 ^ N * √(Cv m z).det) := by
  obtain ⟨h1, h2⟩ := kac_split (fun k : Kp N m => ak k.1) (fun k => ck k.1) hA
  have hm := spl_mp (N := N) m
  have e : ∀ β : Coef N m, ((A ∩ Zz β).encard : ℝ≥0∞) =
      (fun p : (Fin N → ℝ) × (Fin N → Kp N m → ℝ) => ((A ∩ Zr (fun k : Kp N m => ak k.1)
        (fun k => ck k.1) p.1 p.2).encard : ℝ≥0∞)) (spl β) := fun β => by
    simp only [Zr_spl]
  simp_rw [e]
  refine ⟨h1.comp_quasiMeasurePreserving hm.quasiMeasurePreserving, ?_⟩
  have h1' := h1
  rw [← hm.map_eq] at h1'
  refine (lintegral_map' h1' hm.measurable.aemeasurable).symm.trans ?_
  rw [hm.map_eq, h2]
  refine lintegral_congr fun z => ?_
  set v := ft (fun k : Kp N m => ak k.1) (fun k => ck k.1) z with hv
  have hvk : ∀ k : Kp N m, v k ^ 2 = Wt ak ck k.1 z := fun k => ft_sq k.1 z
  have hq := qv_pos v
  have w0 : Wt ak ck (k0 N m) z = 1 := by simp [Wt, ak_k0, ck_k0]
  have hZ : Zf (ak (N := N) (m := m)) ck z = qv v ^ 2 := by
    rw [qv_sq, Zf, Fintype.sum_eq_add_sum_subtype_ne _ (k0 N m), w0, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [← hvk k]; ring
  have s1 : ∀ i, ∑ k : Idx N m, ak k i * Wt ak ck k z = ∑ k : Kp N m, ak k.1 i * v k ^ 2 :=
    fun i => by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (k0 N m), ak_k0, Pi.zero_apply, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [← hvk k]
  have s2 : ∀ i j, ∑ k : Idx N m, ak k i * ak k j * Wt ak ck k z =
      ∑ k : Kp N m, ak k.1 i * ak k.1 j * v k ^ 2 := fun i j => by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (k0 N m), ak_k0, Pi.zero_apply, zero_mul, zero_mul,
        zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [← hvk k]
  have hM : (ftD (fun k : Kp N m => ak k.1) (fun k => ck k.1) z)ᵀ * (Rm v * Rm v) *
      ftD (fun k : Kp N m => ak k.1) (fun k => ck k.1) z = (qv v ^ 2 / 4) • Cv m z := by
    set D := ftD (fun k : Kp N m => ak k.1) (fun k => ck k.1) z with hD
    have hDk : ∀ k j, D k j = v k * ak k.1 j / 2 := fun k j => rfl
    have hu : ∀ j, (v ᵥ* D) j = (∑ k : Kp N m, ak k.1 j * v k ^ 2) / 2 := fun j => by
      rw [vecMul, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [hDk]; ring
    rw [Rm_sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, mulVec_transpose]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, vecMulVec_apply, hu, hu, Cv, Cov,
      of_apply, mu, mu, s1, s1, s2, hZ, mul_apply]
    have : ∑ k, Dᵀ i k * D k j = (∑ k : Kp N m, ak k.1 i * ak k.1 j * v k ^ 2) / 4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, hDk, hDk]; ring
    rw [this, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hM, det_smul, Fintype.card_fin, Real.sqrt_mul (show (0 : ℝ) ≤ (qv v ^ 2 / 4) ^ N by positivity)]
  have e3 : √((qv v ^ 2 / 4) ^ N) = (qv v / 2) ^ N := by
    rw [show (qv v ^ 2 / 4) ^ N = ((qv v / 2) ^ N) ^ 2 by rw [← pow_mul, mul_comm N 2, pow_mul]; ring]
    exact Real.sqrt_sq (by positivity)
  have e4 : ((√(2 * Real.pi))⁻¹ / qv v) ^ N * ((qv v / 2) ^ N * √(Cv m z).det) =
      (1 / 2 ^ N * √(Cv m z).det) * (√(2 * Real.pi))⁻¹ ^ N := by
    rw [← mul_assoc, ← mul_pow, show (√(2 * Real.pi))⁻¹ / qv v * (qv v / 2) =
      (1 / 2) * (√(2 * Real.pi))⁻¹ by field_simp, mul_pow, div_pow, one_pow]
    ring
  rw [e3, e4, ENNReal.ofReal_mul (by positivity), mul_assoc, eDet_val,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end DHEQ
