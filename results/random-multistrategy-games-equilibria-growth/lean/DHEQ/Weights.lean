import DHEQ.Defs
import DHEQ.Exp

/-! The exponential family of the paper, in the variables `z_i = 2 log t_i`. -/

open MeasureTheory Matrix

namespace DHEQ

variable {N : ℕ}

noncomputable def ak {m : ℕ} (k : Idx N m) (j : Fin N) : ℝ := k.1 j.castSucc
noncomputable def ck {m : ℕ} (k : Idx N m) : ℝ := (Nat.multinomial Finset.univ k.1 : ℝ) ^ 2

/-- `Cov_z`, for `m = d - 1`. -/
noncomputable def Cv (m : ℕ) (z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Cov (ak (N := N) (m := m)) ck z

/-- `(z₁, …, z_N, 0)`. -/
def zz (z : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.snoc z 0
noncomputable def TT (z : Fin N → ℝ) : ℝ := ∑ j, Real.exp (zz z j / 2)
/-- Frequencies `x_i(z)`. -/
noncomputable def xz (z : Fin N → ℝ) (j : Fin (N + 1)) : ℝ := Real.exp (zz z j / 2) / TT z

theorem TT_pos (z : Fin N → ℝ) : 0 < TT z :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
theorem xz_pos (z : Fin N → ℝ) (j) : 0 < xz z j := div_pos (Real.exp_pos _) (TT_pos z)
theorem xz_sum (z : Fin N → ℝ) : ∑ j, xz z j = 1 := by
  simp only [xz]; rw [← Finset.sum_div]; exact div_self (TT_pos z).ne'
theorem xz_sum' (z : Fin N → ℝ) : xz z (Fin.last N) + ∑ j : Fin N, xz z j.castSucc = 1 := by
  rw [← xz_sum z, Fin.sum_univ_castSucc, add_comm]

theorem zz_cont (j : Fin (N + 1)) : Continuous fun z : Fin N → ℝ => zz z j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [zz] using continuous_const
  · simpa [zz] using continuous_apply i
theorem TT_cont : Continuous (TT (N := N)) :=
  continuous_finsetSum _ fun j _ => ((zz_cont j).div_const 2).rexp
theorem xz_cont (j : Fin (N + 1)) : Continuous fun z : Fin N → ℝ => xz z j :=
  (((zz_cont j).div_const 2).rexp).div TT_cont fun z => (TT_pos z).ne'

theorem ck_pos {m : ℕ} (k : Idx N m) : 0 < ck k := by
  have := Nat.multinomial_pos Finset.univ k.1
  unfold ck; positivity

/-- The exponent `m e_n`. -/
def k0 (N m : ℕ) : Idx N m := ⟨Pi.single (Fin.last N) m, by simp⟩
instance (m : ℕ) : Nonempty (Idx N m) := ⟨k0 N m⟩

theorem ak_k0 (m : ℕ) : ak (k0 N m) = 0 := by
  funext j; simp [ak, k0, Pi.single_apply, (Fin.castSucc_lt_last j).ne]
theorem ck_k0 (m : ℕ) : ck (k0 N m) = 1 := by
  have h := Nat.multinomial_spec Finset.univ (k0 N m).1
  have h1 : ∏ i, ((k0 N m).1 i).factorial = m.factorial := by
    rw [Fin.prod_univ_castSucc]
    simp [k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne]
  have h2 : ∑ i, (k0 N m).1 i = m := by simp [k0]
  rw [h1, h2] at h
  have : Nat.multinomial Finset.univ (k0 N m).1 = 1 :=
    Nat.eq_of_mul_eq_mul_left m.factorial_pos (by rw [h, mul_one])
  simp [ck, this]

theorem ak_span {m : ℕ} (hm : 1 ≤ m) : Span (ak (N := N) (m := m)) := by
  intro u hu
  funext j
  let k : Idx N m := ⟨Pi.single (Fin.last N) (m - 1) + Pi.single j.castSucc 1, by
    simp only [Finset.mem_piAntidiag, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true, ne_eq, implies_true, and_true]
    omega⟩
  have h := hu k (k0 N m)
  rw [ak_k0, zero_dotProduct] at h
  have h2 : ak k = Pi.single j 1 := by
    funext i
    simp only [ak, k, Pi.add_apply, Pi.single_apply, (Fin.castSucc_lt_last i).ne, if_false,
      zero_add, Fin.castSucc_inj]
    split_ifs <;> simp
  rw [h2] at h
  simpa using h

theorem Cv_cont (m : ℕ) : Continuous (Cv (N := N) m) := Cov_cont ck_pos
theorem Cv_det_pos {m : ℕ} (hm : 1 ≤ m) (z : Fin N → ℝ) : 0 < (Cv m z).det :=
  Cov_det_pos ck_pos (ak_span hm) z

theorem exp_ak {m : ℕ} (k : Idx N m) (z : Fin N → ℝ) :
    Real.exp (ak k ⬝ᵥ z) = ∏ j, Real.exp (zz z j) ^ k.1 j := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum, Fin.sum_univ_castSucc]
  simp [zz, dotProduct, ak]

end DHEQ
