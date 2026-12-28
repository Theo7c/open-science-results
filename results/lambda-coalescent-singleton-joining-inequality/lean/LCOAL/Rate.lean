import LCOAL.Defs

/-! Facts about the rates: nonnegative, `rate b 2` nonincreasing in `b`, and the splitting identity. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} [IsFiniteMeasure Λ] {θ : ℝ}

lemma pw_integrable (i j : ℕ) :
    Integrable (fun x : unitInterval => (x : ℝ) ^ i * (1 - (x : ℝ)) ^ j) Λ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure Λ] in
lemma rate_nonneg (b m : ℕ) : 0 ≤ rate Λ b m :=
  integral_nonneg fun x => mul_nonneg (pow_nonneg x.2.1 _) (pow_nonneg (sub_nonneg.2 x.2.2) _)

lemma rate_succ_le (b : ℕ) : rate Λ (b + 1) 2 ≤ rate Λ b 2 := by
  refine integral_mono (pw_integrable _ _) (pw_integrable _ _) fun x => ?_
  have h0 := x.2.1
  have h1 := x.2.2
  simp only [Nat.sub_self, pow_zero, one_mul]
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)

lemma rate_anti {a b : ℕ} (h : a ≤ b) : rate Λ b 2 ≤ rate Λ a 2 :=
  antitone_nat_of_succ_le (f := fun b => rate Λ b 2) rate_succ_le h

lemma rate_split {n j : ℕ} (h2 : 2 ≤ j) (hn : j ≤ n) :
    rate Λ n j = rate Λ (n + 1) j + rate Λ (n + 1) (j + 1) := by
  unfold rate
  rw [← integral_add (pw_integrable _ _) (pw_integrable _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 2 + i - 2 = i := by omega
  have e2 : 2 + i + k - (2 + i) = k := by omega
  have e3 : 2 + i + k + 1 - (2 + i) = k + 1 := by omega
  have e4 : 2 + i + 1 - 2 = i + 1 := by omega
  have e5 : 2 + i + k + 1 - (2 + i + 1) = k := by omega
  simp only [e1, e2, e3, e4, e5]
  ring

omit [IsFiniteMeasure Λ] in
lemma totalRate_nonneg (hθ : 0 < θ) (b : ℕ) : 0 ≤ totalRate Λ θ b := by
  unfold totalRate
  have : 0 ≤ ∑ m ∈ Icc 2 b, (b.choose m : ℝ) * rate Λ b m :=
    sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _ _)
  positivity

omit [IsFiniteMeasure Λ] in
lemma totalRate_pos (hθ : 0 < θ) {b : ℕ} (hb : b ≠ 0) : 0 < totalRate Λ θ b := by
  unfold totalRate
  have : 0 ≤ ∑ m ∈ Icc 2 b, (b.choose m : ℝ) * rate Λ b m :=
    sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _ _)
  have h : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  positivity

/-- Pascal's rule applied to a sum over mergers. -/
lemma pascal_sum (R : ℕ → ℝ) (G : ℕ → ℝ) (y : ℕ) :
    ∑ m ∈ Icc 2 (y + 1), R m * ((y + 1).choose m : ℝ) * G (y + 1 - m + 1)
      = ∑ m ∈ Icc 2 y, R m * (y.choose m : ℝ) * G (y - m + 1 + 1) + y * R 2 * G y
        + ∑ m ∈ Icc 2 y, R (m + 1) * (y.choose m : ℝ) * G (y - m + 1) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have a1 : ∑ m ∈ Icc 2 (y + 1), R m * ((y + 1).choose m : ℝ) * G (y + 1 - m + 1)
      = ∑ m ∈ Icc 2 (y + 1), R m * (y.choose m : ℝ) * G (y + 1 - m + 1)
        + ∑ m ∈ Icc 2 (y + 1), R m * (y.choose (m - 1) : ℝ) * G (y + 1 - m + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.1 hm).1
    have : 2 + i = (i + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ]
    push_cast
    ring
  have a2 : ∑ m ∈ Icc 2 (y + 1), R m * (y.choose m : ℝ) * G (y + 1 - m + 1)
      = ∑ m ∈ Icc 2 y, R m * (y.choose m : ℝ) * G (y - m + 1 + 1) := by
    rw [sum_Icc_succ_top (by omega)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun m hm => ?_
    have := (mem_Icc.1 hm).2
    rw [show y + 1 - m = y - m + 1 by omega]
  have a3 : ∑ m ∈ Icc 2 (y + 1), R m * (y.choose (m - 1) : ℝ) * G (y + 1 - m + 1)
      = ∑ m ∈ Icc 1 y, R (m + 1) * (y.choose m : ℝ) * G (y - m + 1) := by
    symm
    refine sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [mem_Icc] at hm; exact ⟨m - 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro m hm
      simp only [mem_Icc] at hm
      rw [Nat.add_sub_cancel, show y + 1 - (m + 1) = y - m by omega]
  have a4 : Icc 1 y = insert 1 (Icc 2 y) := by
    ext m; simp only [mem_Icc, mem_insert]; omega
  rw [a1, a2, a3, a4, sum_insert (by simp), Nat.choose_one_right, show y - 1 + 1 = y by omega]
  ring

lemma totalRate_succ (n : ℕ) :
    totalRate Λ θ (n + 1) = totalRate Λ θ n + θ / 2 + n * rate Λ (n + 1) 2 := by
  have h := pascal_sum (rate Λ (n + 1)) (fun _ => 1) n
  simp only [mul_one] at h
  have h2 : ∑ m ∈ Icc 2 n, (n.choose m : ℝ) * rate Λ n m
      = ∑ m ∈ Icc 2 n, rate Λ (n + 1) m * (n.choose m : ℝ)
        + ∑ m ∈ Icc 2 n, rate Λ (n + 1) (m + 1) * (n.choose m : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [rate_split (mem_Icc.1 hm).1 (mem_Icc.1 hm).2]; ring
  unfold totalRate
  rw [h2]
  simp only [mul_comm (((n + 1).choose _ : ℕ) : ℝ)]
  rw [h]
  push_cast
  ring

end LCOAL
