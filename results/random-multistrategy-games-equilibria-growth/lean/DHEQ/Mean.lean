import DHEQ.Weights

/-! Step 1: `E k_i² / w_i` does not depend on `i`; hence `E k_i ≤ m √n x_i`. -/

open MeasureTheory Matrix

namespace DHEQ

variable {N : ℕ}

theorem prod_ite_one (i : Fin (N + 1)) (f g : Fin (N + 1) → ℝ) :
    ∏ j, (if j = i then g j else 1) * f j = g i * ∏ j, f j := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i g, if_pos (Finset.mem_univ _)]

theorem mult_step (k : Fin (N + 1) → ℕ) (i : Fin (N + 1)) {n : ℕ} (hk : ∑ j, k j = n) :
    ((k i : ℝ) + 1) * (Nat.multinomial Finset.univ (k + Pi.single i 1) : ℝ) =
      ((n : ℝ) + 1) * (Nat.multinomial Finset.univ k : ℝ) := by
  have h1 := Nat.multinomial_spec Finset.univ k
  have h2 := Nat.multinomial_spec Finset.univ (k + Pi.single i 1)
  have h3 : ∑ j, (k + Pi.single i 1 : Fin (N + 1) → ℕ) j = n + 1 := by simp [Finset.sum_add_distrib, hk]
  rw [hk] at h1; rw [h3, Nat.factorial_succ, ← h1] at h2
  have h4 : ((∏ j, ((k + Pi.single i 1 : Fin (N + 1) → ℕ) j).factorial : ℕ) : ℝ) =
      ((k i : ℝ) + 1) * ∏ j, ((k j).factorial : ℝ) := by
    rw [← prod_ite_one i (fun j => ((k j).factorial : ℝ)) (fun j => (k j : ℝ) + 1)]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp [Nat.factorial_succ]
    · simp [h]
  have h5 : (0 : ℝ) < ∏ j, ((k j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (k j).factorial_pos
  have h6 := congrArg (Nat.cast : ℕ → ℝ) h2
  rw [Nat.cast_mul, h4] at h6
  push_cast at h6
  refine mul_left_cancel₀ h5.ne' ?_
  linarith

def up {n : ℕ} (i : Fin (N + 1)) (k : Idx N n) : Idx N (n + 1) := ⟨k.1 + Pi.single i 1,
  Finset.mem_piAntidiag.2 ⟨by
    have h : ∑ j, k.1 j = n := (Finset.mem_piAntidiag.1 k.2).1
    change ∑ j, (k.1 j + (Pi.single i 1 : Fin (N + 1) → ℕ) j) = _
    rw [Finset.sum_add_distrib, h]; simp, fun _ _ => Finset.mem_univ _⟩⟩

theorem idx_sum' {m : ℕ} (k : Idx N m) : ∑ j, k.1 j = m := (Finset.mem_piAntidiag.1 k.2).1

noncomputable def Ws (m : ℕ) (z : Fin N → ℝ) (k : Idx N m) : ℝ := Wt ak ck k z

theorem Ws_eq {m : ℕ} (z : Fin N → ℝ) (k : Idx N m) : Ws m z k =
    (Nat.multinomial Finset.univ k.1 : ℝ) ^ 2 * ∏ j, Real.exp (zz z j) ^ k.1 j := by
  rw [Ws, Wt, exp_ak, ck]

theorem second (n : ℕ) (z : Fin N → ℝ) (i : Fin (N + 1)) :
    ∑ k : Idx N (n + 1), (k.1 i : ℝ) ^ 2 * Ws (n + 1) z k =
      Real.exp (zz z i) * (((n : ℝ) + 1) ^ 2 * ∑ k : Idx N n, Ws n z k) := by
  rw [← Fintype.sum_of_injective (up (n := n) i) (fun k l h => by
      refine Subtype.ext (add_right_cancel (b := Pi.single i 1) ?_)
      exact congrArg Subtype.val h)
    (fun k => Real.exp (zz z i) * (((n : ℝ) + 1) ^ 2 * Ws n z k)) _ ?_ ?_]
  · rw [Finset.mul_sum, Finset.mul_sum]
  · intro k hk
    have : k.1 i = 0 := by
      by_contra h0
      refine hk ⟨⟨k.1 - Pi.single i 1, ?_⟩, ?_⟩
      · have h1 : (k.1 - Pi.single i 1) + Pi.single i 1 = k.1 := by
          funext j; by_cases h : j = i
          · subst h; simp; omega
          · simp [h]
        have h2 := idx_sum' k
        rw [← h1] at h2
        change ∑ j, ((k.1 - Pi.single i 1 : Fin (N + 1) → ℕ) j + (Pi.single i 1 : Fin (N + 1) → ℕ) j) = _ at h2
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)] at h2
        exact Finset.mem_piAntidiag.2 ⟨Nat.succ.inj h2, fun _ _ => Finset.mem_univ _⟩
      · refine Subtype.ext ?_
        funext j; simp only [up, Pi.add_apply, Pi.sub_apply]; by_cases h : j = i
        · subst h; simp; omega
        · simp [h]
    simp [this]
  · intro k
    have h1 := mult_step k.1 i (idx_sum' k)
    have h2 : ∏ j, Real.exp (zz z j) ^ (up i k).1 j =
        Real.exp (zz z i) * ∏ j, Real.exp (zz z j) ^ k.1 j := by
      rw [← prod_ite_one i (fun j => Real.exp (zz z j) ^ k.1 j) (fun j => Real.exp (zz z j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst h; simp [up, pow_succ, mul_comm]
      · simp [up, h]
    have h3 : (((up i k).1 i : ℕ) : ℝ) = (k.1 i : ℝ) + 1 := by simp [up]
    rw [Ws_eq, Ws_eq, h2, h3]
    calc _ = Real.exp (zz z i) * ((((n : ℝ) + 1) * (Nat.multinomial Finset.univ k.1 : ℝ)) ^ 2 *
          ∏ j, Real.exp (zz z j) ^ k.1 j) := by ring
      _ = _ := by rw [← h1]; simp only [up]; ring

/-- All `n` means `E k_j`. -/
noncomputable def mn (m : ℕ) (z : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  (∑ k : Idx N m, (k.1 j : ℝ) * Ws m z k) / ∑ k : Idx N m, Ws m z k

theorem Ws_pos {m : ℕ} (z : Fin N → ℝ) (k : Idx N m) : 0 < Ws m z k := Wt_pos ck_pos k z
theorem Ws_sum_pos (m : ℕ) (z : Fin N → ℝ) : 0 < ∑ k : Idx N m, Ws m z k :=
  Finset.sum_pos (fun k _ => Ws_pos z k) Finset.univ_nonempty

theorem mn_nonneg (m : ℕ) (z : Fin N → ℝ) (j) : 0 ≤ mn m z j :=
  div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (Ws_pos z k).le)
    (Ws_sum_pos m z).le

theorem mn_sum (m : ℕ) (z : Fin N → ℝ) : ∑ j, mn m z j = m := by
  simp only [mn]
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_iff (Ws_sum_pos m z).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]; congr 1; exact_mod_cast idx_sum' k

theorem mn_mu (m : ℕ) (z : Fin N → ℝ) (j : Fin N) :
    mn m z j.castSucc = mu (ak (N := N) (m := m)) ck z j := rfl

/-- `E k_j²`. -/
noncomputable def E2 (m : ℕ) (z : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  (∑ k : Idx N m, (k.1 j : ℝ) ^ 2 * Ws m z k) / ∑ k : Idx N m, Ws m z k

theorem jensen {ι : Type*} [Fintype ι] (f w : ι → ℝ) (hw : ∀ k, 0 < w k) (hS : 0 < ∑ k, w k) :
    ((∑ k, f k * w k) / ∑ k, w k) ^ 2 ≤ (∑ k, f k ^ 2 * w k) / ∑ k, w k := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => f k * √(w k)) (fun k => √(w k))
  have e1 : ∀ k, f k * √(w k) * √(w k) = f k * w k := fun k => by
    rw [mul_assoc, Real.mul_self_sqrt (hw k).le]
  have e2 : ∀ k, (f k * √(w k)) ^ 2 = f k ^ 2 * w k := fun k => by
    rw [mul_pow, Real.sq_sqrt (hw k).le]
  have e3 : ∀ k, √(w k) ^ 2 = w k := fun k => Real.sq_sqrt (hw k).le
  simp only [e1, e2, e3] at this
  rw [div_pow, div_le_div_iff₀ (by positivity) hS]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right this hS.le
    _ = _ := by ring

theorem mn_sq_le (m : ℕ) (z : Fin N → ℝ) (i) : mn m z i ^ 2 ≤ E2 m z i :=
  jensen _ _ (Ws_pos z) (Ws_sum_pos m z)

theorem E2_sum (m : ℕ) (z : Fin N → ℝ) : ∑ j, E2 m z j ≤ (m : ℝ) ^ 2 := by
  simp only [E2]
  rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ (Ws_sum_pos m z), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Ws_pos z k).le
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => (k.1 j : ℝ))
    (fun j _ => Nat.cast_nonneg _)
  refine this.trans (le_of_eq ?_)
  congr 1; exact_mod_cast idx_sum' k

theorem E2_eq (n : ℕ) (z : Fin N → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j, E2 (n + 1) z j = R * Real.exp (zz z j / 2) ^ 2 := by
  refine ⟨(((n : ℝ) + 1) ^ 2 * ∑ k : Idx N n, Ws n z k) / ∑ k : Idx N (n + 1), Ws (n + 1) z k,
    div_nonneg (mul_nonneg (by positivity) (Ws_sum_pos n z).le) (Ws_sum_pos _ z).le, fun j => ?_⟩
  rw [E2, second, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (zz z j / 2) = zz z j by push_cast; ring]
  ring

theorem mn_le {m : ℕ} (hm : 1 ≤ m) (z : Fin N → ℝ) (i : Fin (N + 1)) :
    mn m z i ≤ m * √((N : ℝ) + 1) * xz z i := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨R, hR, h2⟩ := E2_eq n z
  have hT := TT_pos z
  have hs : (√R * TT z) ^ 2 ≤ (√((N : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    have c1 : (√R * TT z) ^ 2 ≤ ((N : ℝ) + 1) * ∑ j, E2 (n + 1) z j := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
        (f := fun j => √R * Real.exp (zz z j / 2))
      rw [← Finset.mul_sum] at this
      simp only [mul_pow, Real.sq_sqrt hR, Finset.card_univ, Fintype.card_fin] at this
      simp only [h2, TT, mul_pow, Real.sq_sqrt hR]
      rw [Nat.cast_add, Nat.cast_one] at this
      exact this
    refine c1.trans ((mul_le_mul_of_nonneg_left (E2_sum _ z) (by positivity)).trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs' := (le_abs_self _).trans (abs_le_of_sq_le_sq hs (by positivity))
  have h3 : mn (n + 1) z i ≤ √R * Real.exp (zz z i / 2) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt hR, ← h2]; exact mn_sq_le _ z i
  calc _ ≤ √R * Real.exp (zz z i / 2) := h3
    _ = (√R * TT z) * xz z i := by rw [xz]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs'.trans (le_of_eq (mul_comm _ _))) (xz_pos z i).le

end DHEQ
