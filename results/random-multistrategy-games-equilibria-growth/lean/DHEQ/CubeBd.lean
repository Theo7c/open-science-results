import DHEQ.Mean
import DHEQ.Box

/-! Step 3: the bounds on unit cubes. -/

open MeasureTheory Matrix
open scoped ENNReal

namespace DHEQ

variable {N : ℕ}

/-- Unit cube with lower corner `c ∈ ℤ^N`. -/
def Qc (c : Fin N → ℤ) : Set (Fin N → ℝ) := Set.pi Set.univ fun i => Set.Ico (c i : ℝ) (c i + 1)

theorem Qc_meas (c : Fin N → ℤ) : MeasurableSet (Qc c) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
theorem Qc_vol (c : Fin N → ℤ) : volume (Qc c) = 1 := by simp [Qc, volume_pi_pi]

/-- `D(z) = x₁(z) … x_n(z)`. -/
noncomputable def DD' (z : Fin N → ℝ) : ℝ := ∏ j, xz z j
theorem DD'_pos (z : Fin N → ℝ) : 0 < DD' z := Finset.prod_pos fun j _ => xz_pos z j
theorem DD'_cont : Continuous (DD' (N := N)) := continuous_finsetProd _ fun j _ => xz_cont j

theorem Qc_zz {c : Fin N → ℤ} {z z' : Fin N → ℝ} (hz : z ∈ Qc c) (hz' : z' ∈ Qc c)
    (j : Fin (N + 1)) : zz z' j ≤ zz z j + 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [zz]
  · have h1 := hz i (Set.mem_univ i)
    have h2 := hz' i (Set.mem_univ i)
    simp only [zz, Fin.snoc_castSucc]
    linarith [h1.1, h2.2]

theorem half_step {a b : ℝ} (h : a ≤ b + 1) :
    Real.exp (a / 2) ≤ Real.exp (1 / 2) * Real.exp (b / 2) := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-- Frequencies vary by at most a factor `e` on a unit cube. -/
theorem Qc_xz {c : Fin N → ℤ} {z z' : Fin N → ℝ} (hz : z ∈ Qc c) (hz' : z' ∈ Qc c)
    (j : Fin (N + 1)) : xz z' j ≤ Real.exp 1 * xz z j := by
  have hT := TT_pos z
  have hT' := TT_pos z'
  have h1 := half_step (Qc_zz hz hz' j)
  have h2 : TT z ≤ Real.exp (1 / 2) * TT z' := by
    rw [TT, TT, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => half_step (Qc_zz hz' hz i)
  have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [xz, xz, ← mul_div_assoc, div_le_div_iff₀ hT' hT, he]
  calc _ ≤ (Real.exp (1 / 2) * Real.exp (zz z j / 2)) * (Real.exp (1 / 2) * TT z') :=
        mul_le_mul h1 h2 hT.le (by positivity)
    _ = _ := by ring

theorem mn_last (m : ℕ) (z : Fin N → ℝ) :
    mn m z (Fin.last N) = m - ∑ i, mu (ak (N := N) (m := m)) ck z i := by
  have h := mn_sum m z
  rw [Fin.sum_univ_castSucc] at h
  simp only [mn_mu] at h
  linarith

theorem vol_img {m : ℕ} (hm : 1 ≤ m) {c : Fin N → ℤ} {z : Fin N → ℝ} (hz : z ∈ Qc c) :
    volume (mu (ak (N := N) (m := m)) ck '' Qc c) ≤
      ENNReal.ofReal (((N : ℝ) + 1) * (m * √((N : ℝ) + 1) * Real.exp 1) ^ N * DD' z) := by
  have hb : ∀ z' ∈ Qc c, ∀ j, mn m z' j ≤ m * √((N : ℝ) + 1) * Real.exp 1 * xz z j :=
    fun z' hz' j => (mn_le hm z' j).trans (by
      rw [mul_assoc _ (Real.exp 1)]
      exact mul_le_mul_of_nonneg_left (Qc_xz hz hz' j) (by positivity))
  refine box _ (xz z) _ m (xz_pos z) (by positivity) (xz_sum z) ?_ ?_
  · rintro _ ⟨z', hz', rfl⟩ i
    exact ⟨mn_nonneg m z' i.castSucc, hb z' hz' i.castSucc⟩
  · rintro _ ⟨z', hz', rfl⟩
    rw [← mn_last]
    exact ⟨mn_nonneg m z' _, hb z' hz' _⟩

theorem vol_img' {m : ℕ} (A : Set (Fin N → ℝ)) :
    volume (mu (ak (N := N) (m := m)) ck '' A) ≤ ENNReal.ofReal ((m : ℝ) ^ N) := by
  refine (box_last _ (fun _ => (m : ℝ)) (fun _ => Nat.cast_nonneg _) ?_).trans (by simp)
  rintro _ ⟨z', -, rfl⟩ i
  refine ⟨mn_nonneg m z' i.castSucc, ?_⟩
  rw [← mn_mu, ← mn_sum m z']
  exact Finset.single_le_sum (fun j _ => mn_nonneg m z' j) (Finset.mem_univ _)

theorem Cn_nonneg (N : ℕ) : 0 ≤ Cn N := by unfold Cn; positivity
theorem Cn_eq (N : ℕ) : Cn N = √((N : ℝ) + 1) * √((Real.exp 1 * √((N : ℝ) + 1)) ^ N) := by
  rw [Cn, Real.sqrt_eq_rpow ((Real.exp 1 * √((N : ℝ) + 1)) ^ N), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

theorem cube_sqrt {m : ℕ} (hm : 1 ≤ m) (c : Fin N → ℤ) :
    ∫⁻ z in Qc c, ENNReal.ofReal √(Cv m z).det ≤
      ENNReal.ofReal (Cn N * √((m : ℝ) ^ N)) * ∫⁻ z in Qc c, ENNReal.ofReal √(DD' z) := by
  have hpt : ∀ z ∈ Qc c, ∫⁻ z in Qc c, ENNReal.ofReal √(Cv m z).det ≤
      ENNReal.ofReal (Cn N * √((m : ℝ) ^ N)) * ENNReal.ofReal √(DD' z) := fun z hz => by
    have h := (int_sqrt_sq (a := ak (N := N) (m := m)) ck_pos (ak_span hm) (Qc_meas c)
      (Qc_vol c)).trans (vol_img hm hz)
    have hD := DD'_pos z
    have e : ENNReal.ofReal (((N : ℝ) + 1) * (m * √((N : ℝ) + 1) * Real.exp 1) ^ N * DD' z) =
        (ENNReal.ofReal (Cn N * √((m : ℝ) ^ N)) * ENNReal.ofReal √(DD' z)) ^ 2 := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Cn_nonneg N) (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (Cn_nonneg N) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))]
      congr 1
      have a1 := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)
      have a2 := Real.sq_sqrt (show (0 : ℝ) ≤ (Real.exp 1 * √((N : ℝ) + 1)) ^ N by positivity)
      have a3 := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ N by positivity)
      have a4 := Real.sq_sqrt hD.le
      rw [Cn_eq]
      calc _ = ((N : ℝ) + 1) * (Real.exp 1 * √((N : ℝ) + 1)) ^ N * (m : ℝ) ^ N * DD' z := by
            rw [mul_assoc (m : ℝ), mul_pow (m : ℝ), mul_comm (√((N : ℝ) + 1)) (Real.exp 1)]; ring
        _ = √((N : ℝ) + 1) ^ 2 * √((Real.exp 1 * √((N : ℝ) + 1)) ^ N) ^ 2 * √((m : ℝ) ^ N) ^ 2 *
            √(DD' z) ^ 2 := by rw [a2, a3, a4, a1]
        _ = _ := by ring
    rw [e] at h
    exact le_of_not_gt fun h' => absurd h (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero h'))
  calc _ = ∫⁻ _ in Qc c, (∫⁻ z in Qc c, ENNReal.ofReal √(Cv m z).det) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Qc_vol, mul_one]
    _ ≤ ∫⁻ z in Qc c, ENNReal.ofReal (Cn N * √((m : ℝ) ^ N)) * ENNReal.ofReal √(DD' z) :=
        setLIntegral_mono' (Qc_meas c) hpt
    _ = _ := lintegral_const_mul _ (DD'_cont.sqrt.measurable.ennreal_ofReal)

theorem cube_sq {m : ℕ} (hm : 1 ≤ m) (c : Fin N → ℤ) :
    ∫⁻ z in Qc c, ENNReal.ofReal (Cv m z).det ≤ ENNReal.ofReal ((m : ℝ) ^ N) := by
  change ∫⁻ z in Qc c, ENNReal.ofReal (Cov _ _ z).det ≤ _
  rw [int_det ck_pos (ak_span hm) (Qc_meas c)]
  exact vol_img' _

end DHEQ
