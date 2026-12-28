import LCOAL.Eppf

/-! The Lemma and the Theorem of the written proof, on block sizes. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} [IsFiniteMeasure Λ] {θ : ℝ}

/-- `L_N(a;c)` with `N = a + 1 + |c|`; `h_{N-1} = rate (N+1) 2`. -/
noncomputable def LL (Λ : Measure unitInterval) (θ : ℝ) (a : ℕ) (c : Multiset ℕ) : ℝ :=
  θ / 2 * p Λ θ ((a + 1) ::ₘ c) - a / 2 * rate Λ (a + 1 + c.sum + 1) 2 * p Λ θ (a ::ₘ 1 ::ₘ c)

/-- `D_n(b;c)` with `n = b + 2 + |c|`. -/
noncomputable def DD (Λ : Measure unitInterval) (θ : ℝ) (b : ℕ) (c : Multiset ℕ) : ℝ :=
  p Λ θ ((b + 1) ::ₘ 1 ::ₘ c) - b * p Λ θ (b ::ₘ 2 ::ₘ c)

/-- The arithmetic step behind identity (I). -/
lemma real_step {C C1 d a P Q h h' r : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hh : h' ≤ h)
    (e : C1 * d = (a + 1) * C) :
    C / d * (r * P + a * (r * P - d / 2 * h * Q)) ≤ r * (C1 * P) - a / 2 * h' * (C * Q) := by
  have hC1 : C1 = (a + 1) * C / d := by field_simp; linarith
  have : r * (C1 * P) - a / 2 * h' * (C * Q) - C / d * (r * P + a * (r * P - d / 2 * h * Q))
      = a / 2 * C * Q * (h - h') := by
    rw [hC1]; field_simp; ring
  have h2 : 0 ≤ a / 2 * C * Q * (h - h') := by
    have := sub_nonneg.2 hh; positivity
  linarith

lemma choose_step {a m : ℕ} (hm : m ≤ a) :
    ((a + 1).choose m : ℝ) * ((a - m + 1 : ℕ) : ℝ) = ((a : ℝ) + 1) * (a.choose m : ℝ) := by
  have h := Nat.choose_mul_succ_eq a m
  rw [show a + 1 - m = a - m + 1 by omega] at h
  have h' : (a.choose m : ℝ) * ((a : ℝ) + 1) = ((a + 1).choose m : ℝ) * ((a - m + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

lemma choose_two_div {a : ℕ} (ha : 2 ≤ a) : (a.choose 2 : ℝ) / ((a - 2 + 1 : ℕ) : ℝ) = a / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.cast_choose_two, show 2 + k - 2 + 1 = k + 1 by omega]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The moves inside the distinguished blocks. -/
noncomputable def OL (Λ : Measure unitInterval) (θ : ℝ) (a : ℕ) (c : Multiset ℕ) : ℝ :=
  θ / 2 * mv Λ θ (p Λ θ) (a + 1 + c.sum) (a + 1) c
    - a / 2 * rate Λ (a + 1 + c.sum + 1) 2
      * (mv Λ θ (p Λ θ) (a + 1 + c.sum) a (1 ::ₘ c) + θ / 2 * p Λ θ (a ::ₘ c))

omit [IsFiniteMeasure Λ] in
lemma LL_rec (hθ : 0 < θ) (a : ℕ) (c : Multiset ℕ) :
    totalRate Λ θ (a + 1 + c.sum) * LL Λ θ a c = OL Λ θ a c
      + (c.map fun x => mv Λ θ (fun u => θ / 2 * p Λ θ ((a + 1) ::ₘ u)
          - a / 2 * rate Λ (a + 1 + c.sum + 1) 2 * p Λ θ (a ::ₘ 1 ::ₘ u)) (a + 1 + c.sum) x (c.erase x)).sum := by
  have h1 := p_rec1 (Λ := Λ) hθ (a + 1) c rfl
  have h2 := p_rec2 (Λ := Λ) hθ a 1 c rfl
  rw [mv_one] at h2
  rw [sum_lin (fun u => p Λ θ ((a + 1) ::ₘ u)) (fun u => p Λ θ (a ::ₘ 1 ::ₘ u))]
  unfold LL OL
  linear_combination θ / 2 * h1 - a / 2 * rate Λ (a + 1 + c.sum + 1) 2 * h2

omit [IsFiniteMeasure Λ] in
lemma OL_one (c : Multiset ℕ) :
    OL Λ θ 1 c = θ / 2 * (rate Λ (2 + c.sum) 2 - rate Λ (2 + c.sum + 1) 2) * p Λ θ (1 ::ₘ c) := by
  unfold OL
  rw [mv_one, show 1 + 1 = 2 from rfl, mv_two]
  push_cast
  ring

lemma OL_big (hθ : 0 < θ) {a : ℕ} (ha : 2 ≤ a) (c : Multiset ℕ)
    (ih : ∀ a', 1 ≤ a' → a' < a → 0 ≤ LL Λ θ a' c) :
    rate Λ (a + 1 + c.sum) 2 * LL Λ θ (a - 1) c ≤ OL Λ θ a c := by
  set N := a + 1 + c.sum with hN
  have key : ∀ m ∈ Icc 2 a, (if m = 2 then rate Λ N 2 * (a / 2 * (θ / 2 * p Λ θ (a ::ₘ c)) + LL Λ θ (a - 1) c) else 0)
      ≤ θ / 2 * (rate Λ N m * ((a + 1).choose m : ℝ) * p Λ θ ((a + 1 - m + 1) ::ₘ c))
        - a / 2 * rate Λ (N + 1) 2 * (rate Λ N m * (a.choose m : ℝ) * p Λ θ ((a - m + 1) ::ₘ 1 ::ₘ c)) := by
    intro m hm
    obtain ⟨h2, hma⟩ := mem_Icc.1 hm
    have hl := ih (a - m + 1) (by omega) (by omega)
    have hd : (0 : ℝ) < ((a - m + 1 : ℕ) : ℝ) := by positivity
    have st := real_step (r := θ / 2) (P := p Λ θ ((a - m + 1 + 1) ::ₘ c)) (h := rate Λ (a - m + 1 + 1 + c.sum + 1) 2)
      hd (Nat.cast_nonneg (a.choose m)) (Nat.cast_nonneg a)
      (p_nonneg (Λ := Λ) hθ ((a - m + 1) ::ₘ 1 ::ₘ c))
      (rate_anti (Λ := Λ) (show a - m + 1 + 1 + c.sum + 1 ≤ N + 1 by omega)) (choose_step hma)
    have hP := p_nonneg (Λ := Λ) hθ ((a - m + 1 + 1) ::ₘ c)
    rw [show a + 1 - m = a - m + 1 by omega]
    have st2 := mul_le_mul_of_nonneg_left st (rate_nonneg (Λ := Λ) N m)
    unfold LL at hl
    split_ifs with h
    · subst h
      rw [choose_two_div ha] at st2
      have e1 : a - 2 + 1 + 1 = a := by omega
      have e2 : a - 2 + 1 = a - 1 := by omega
      have e3 : a - 1 + 1 = a := by omega
      unfold LL
      simp only [e2, e3] at st2 hl ⊢
      refine le_trans (le_trans (mul_le_mul_of_nonneg_left ?_ (rate_nonneg (Λ := Λ) N 2)) st2) (le_of_eq (by ring))
      have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith [mul_nonneg hl (by nlinarith : (0 : ℝ) ≤ a / 2 * a - 1)]
    · refine le_trans (le_trans ?_ st2) (le_of_eq (by ring))
      have hc : (0 : ℝ) ≤ (a.choose m : ℝ) := Nat.cast_nonneg _
      have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have := rate_nonneg (Λ := Λ) N m
      exact mul_nonneg this (mul_nonneg (div_nonneg hc hd.le)
        (add_nonneg (by positivity) (mul_nonneg ha' hl)))
  have s := sum_le_sum key
  rw [sum_ite_eq' , if_pos (mem_Icc.2 ⟨le_rfl, ha⟩), sum_sub_distrib, ← mul_sum, ← mul_sum] at s
  unfold OL
  rw [mv_big _ _ (by omega), mv_big _ _ (by omega), sum_Icc_succ_top (by omega)]
  have top : 0 ≤ θ / 2 * (rate Λ N (a + 1) * ((a + 1).choose (a + 1) : ℝ) * p Λ θ ((a + 1 - (a + 1) + 1) ::ₘ c)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)) (p_nonneg hθ _))
  have hh : 0 ≤ (a : ℝ) / 2 * (θ / 2 * p Λ θ (a ::ₘ c)) * (rate Λ N 2 - rate Λ (N + 1) 2) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (p_nonneg hθ _)))
      (sub_nonneg.2 (rate_succ_le _))
  rw [← hN]
  linarith

/-- The c-moves of `L`, bounded below move by move. -/
lemma LL_move (hθ : 0 < θ) (a : ℕ) (u : Multiset ℕ) {n : ℕ} (hn : a + 1 + u.sum + 1 ≤ n) :
    LL Λ θ a u ≤ θ / 2 * p Λ θ ((a + 1) ::ₘ u) - a / 2 * rate Λ n 2 * p Λ θ (a ::ₘ 1 ::ₘ u) := by
  unfold LL
  have h1 := rate_anti (Λ := Λ) hn
  have h2 := p_nonneg (Λ := Λ) hθ (a ::ₘ 1 ::ₘ u)
  have : (a : ℝ) / 2 * rate Λ n 2 * p Λ θ (a ::ₘ 1 ::ₘ u)
      ≤ a / 2 * rate Λ (a + 1 + u.sum + 1) 2 * p Λ θ (a ::ₘ 1 ::ₘ u) := by gcongr
  linarith

/-- Lemma of the written proof. -/
theorem LL_nonneg (hθ : 0 < θ) : ∀ N a c, a + c.sum = N → 1 ≤ a → 0 ≤ LL Λ θ a c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a c hN ha
    have hO : 0 ≤ OL Λ θ a c := by
      rcases Nat.lt_or_ge a 2 with h | h
      · obtain rfl : a = 1 := by omega
        rw [OL_one]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (rate_succ_le _))) (p_nonneg hθ _)
      · refine le_trans (mul_nonneg (rate_nonneg _ _) ?_)
          (OL_big hθ h c fun a' h1 h2 => ih (a' + c.sum) (by omega) a' c rfl h1)
        exact ih (a - 1 + c.sum) (by omega) (a - 1) c rfl (by omega)
    have hS := LL_rec (Λ := Λ) hθ a c
    have hC : 0 ≤ (c.map fun x => mv Λ θ (fun u => θ / 2 * p Λ θ ((a + 1) ::ₘ u)
          - a / 2 * rate Λ (a + 1 + c.sum + 1) 2 * p Λ θ (a ::ₘ 1 ::ₘ u)) (a + 1 + c.sum) x (c.erase x)).sum := by
      refine Multiset.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have hsx := Multiset.sum_erase hx
      refine mv_nonneg hθ (fun h => ?_) fun m h2 hm => ?_
      · exact le_trans (ih _ (by omega) a (c.erase x) rfl ha) (LL_move hθ a _ (by omega))
      · have e : ((x - m + 1) ::ₘ c.erase x).sum = x - m + 1 + (c.erase x).sum := Multiset.sum_cons _ _
        exact le_trans (ih _ (by omega) a _ rfl ha) (LL_move hθ a _ (by omega))
    exact nonneg_of_mul_nonneg_right (by rw [hS]; exact add_nonneg hO hC)
      (totalRate_pos (Λ := Λ) hθ (by omega : a + 1 + c.sum ≠ 0))

/-- The moves inside the distinguished blocks, for `D`. -/
noncomputable def OD (Λ : Measure unitInterval) (θ : ℝ) (b : ℕ) (c : Multiset ℕ) : ℝ :=
  mv Λ θ (p Λ θ) (b + 2 + c.sum) (b + 1) (1 ::ₘ c) + θ / 2 * p Λ θ ((b + 1) ::ₘ c)
    - b * (mv Λ θ (p Λ θ) (b + 2 + c.sum) b (2 ::ₘ c) + rate Λ (b + 2 + c.sum) 2 * p Λ θ (b ::ₘ 1 ::ₘ c))

omit [IsFiniteMeasure Λ] in
lemma DD_rec (hθ : 0 < θ) (b : ℕ) (c : Multiset ℕ) :
    totalRate Λ θ (b + 2 + c.sum) * DD Λ θ b c = OD Λ θ b c
      + (c.map fun x => mv Λ θ (fun u => 1 * p Λ θ ((b + 1) ::ₘ 1 ::ₘ u)
          - b * p Λ θ (b ::ₘ 2 ::ₘ u)) (b + 2 + c.sum) x (c.erase x)).sum := by
  have h1 := p_rec2 (Λ := Λ) hθ (b + 1) 1 c (n := b + 2 + c.sum) (by ring)
  have h2 := p_rec2 (Λ := Λ) hθ b 2 c rfl
  rw [mv_one] at h1
  rw [mv_two, Multiset.cons_swap 1 b] at h2
  rw [sum_lin (fun u => p Λ θ ((b + 1) ::ₘ 1 ::ₘ u)) (fun u => p Λ θ (b ::ₘ 2 ::ₘ u))]
  unfold DD OD
  linear_combination h1 - b * h2

omit [IsFiniteMeasure Λ] in
lemma OD_big (hθ : 0 < θ) {b : ℕ} (hb : 2 ≤ b) (c : Multiset ℕ)
    (ih : ∀ b', 1 ≤ b' → b' < b → 0 ≤ DD Λ θ b' c) : LL Λ θ b c ≤ OD Λ θ b c := by
  set n := b + 2 + c.sum with hn
  have key : ∀ m ∈ Icc 2 b, (if m = 2 then rate Λ n 2 * (b / 2 * p Λ θ (b ::ₘ 1 ::ₘ c)) else 0)
      ≤ rate Λ n m * ((b + 1).choose m : ℝ) * p Λ θ ((b + 1 - m + 1) ::ₘ 1 ::ₘ c)
        - b * (rate Λ n m * (b.choose m : ℝ) * p Λ θ ((b - m + 1) ::ₘ 2 ::ₘ c)) := by
    intro m hm
    obtain ⟨h2, hma⟩ := mem_Icc.1 hm
    have hl := ih (b - m + 1) (by omega) (by omega)
    have hd : (0 : ℝ) < ((b - m + 1 : ℕ) : ℝ) := by positivity
    have st := real_step (r := 1) (P := p Λ θ ((b - m + 1 + 1) ::ₘ 1 ::ₘ c)) (h := 2) (h' := 2)
      hd (Nat.cast_nonneg (b.choose m)) (Nat.cast_nonneg b)
      (p_nonneg (Λ := Λ) hθ ((b - m + 1) ::ₘ 2 ::ₘ c)) le_rfl (choose_step hma)
    have hP := p_nonneg (Λ := Λ) hθ ((b - m + 1 + 1) ::ₘ 1 ::ₘ c)
    rw [show b + 1 - m = b - m + 1 by omega]
    unfold DD at hl
    have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hcd : (0 : ℝ) ≤ (b.choose m : ℝ) / ((b - m + 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
    have st1 : (b.choose m : ℝ) / ((b - m + 1 : ℕ) : ℝ) * p Λ θ ((b - m + 1 + 1) ::ₘ 1 ::ₘ c)
        ≤ ((b + 1).choose m : ℝ) * p Λ θ ((b - m + 1 + 1) ::ₘ 1 ::ₘ c)
          - b * ((b.choose m : ℝ) * p Λ θ ((b - m + 1) ::ₘ 2 ::ₘ c)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hcd) (le_trans st (le_of_eq (by ring)))
      nlinarith [mul_nonneg hb' hl]
    have st2 := mul_le_mul_of_nonneg_left st1 (rate_nonneg (Λ := Λ) n m)
    refine le_trans (le_trans ?_ st2) (le_of_eq (by ring))
    split_ifs with h
    · subst h
      rw [choose_two_div hb, show b - 2 + 1 + 1 = b by omega]
    · exact mul_nonneg (rate_nonneg _ _) (mul_nonneg hcd hP)
  have s := sum_le_sum key
  rw [sum_ite_eq', if_pos (mem_Icc.2 ⟨le_rfl, hb⟩), sum_sub_distrib, ← mul_sum] at s
  unfold OD LL
  rw [mv_big _ _ (by omega), mv_big _ _ (by omega), sum_Icc_succ_top (by omega)]
  have top : 0 ≤ rate Λ n (b + 1) * ((b + 1).choose (b + 1) : ℝ) * p Λ θ ((b + 1 - (b + 1) + 1) ::ₘ 1 ::ₘ c) :=
    mul_nonneg (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)) (p_nonneg hθ _)
  rw [← hn, show b + 1 + c.sum + 1 = n by omega]
  linarith

omit [IsFiniteMeasure Λ] in
lemma DD_one (c : Multiset ℕ) : DD Λ θ 1 c = 0 := by
  unfold DD
  rw [Multiset.cons_swap 1 2]
  simp

/-- The c-moves contribute nonnegatively, so `ρ_n D_n(b;c) ≥ L_{n-1}(b;c)`. -/
lemma DD_step (hθ : 0 < θ) {b : ℕ} (hb : 2 ≤ b) (c : Multiset ℕ)
    (ih : ∀ b' c', 1 ≤ b' → b' + c'.sum < b + c.sum → 0 ≤ DD Λ θ b' c') :
    LL Λ θ b c ≤ totalRate Λ θ (b + 2 + c.sum) * DD Λ θ b c := by
  rw [DD_rec hθ]
  have h1 := OD_big hθ hb c fun b' h1 h2 => ih b' c h1 (by omega)
  have hC : 0 ≤ (c.map fun x => mv Λ θ (fun u => 1 * p Λ θ ((b + 1) ::ₘ 1 ::ₘ u)
          - b * p Λ θ (b ::ₘ 2 ::ₘ u)) (b + 2 + c.sum) x (c.erase x)).sum := by
    refine Multiset.sum_nonneg fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hsx := Multiset.sum_erase hx
    simp only [one_mul]
    refine mv_nonneg hθ (fun h => ?_) fun m h2 hm => ?_
    · exact ih b (c.erase x) (by omega) (by omega)
    · exact ih b _ (by omega) (by rw [Multiset.sum_cons]; omega)
  linarith

/-- Theorem of the written proof. -/
theorem DD_nonneg (hθ : 0 < θ) : ∀ N b c, b + c.sum = N → 1 ≤ b → 0 ≤ DD Λ θ b c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro b c hN hb
    rcases Nat.lt_or_ge b 2 with h | h
    · obtain rfl : b = 1 := by omega
      rw [DD_one]
    · have h1 := DD_step (Λ := Λ) hθ h c fun b' c' h1 h2 => ih _ (by omega) b' c' rfl h1
      exact nonneg_of_mul_nonneg_right (le_trans (LL_nonneg hθ _ b c rfl hb) h1)
        (totalRate_pos (Λ := Λ) hθ (by omega : b + 2 + c.sum ≠ 0))

lemma DD_ge (hθ : 0 < θ) {b : ℕ} (hb : 2 ≤ b) (c : Multiset ℕ) :
    LL Λ θ b c ≤ totalRate Λ θ (b + 2 + c.sum) * DD Λ θ b c :=
  DD_step hθ hb c fun b' c' h1 _ => DD_nonneg hθ _ b' c' rfl h1

end LCOAL
