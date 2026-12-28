import LCOAL.Ineq
import LCOAL.Consist

/-! Strict inequality for every measure that is not a multiple of the point mass at 0. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} [IsFiniteMeasure Λ] {θ : ℝ}

lemma rate_eq_zero {b m : ℕ} (h : rate Λ b m = 0) :
    ∀ᵐ x : unitInterval ∂Λ, (x : ℝ) ^ (m - 2) * (1 - (x : ℝ)) ^ (b - m) = 0 := by
  unfold rate at h
  rw [integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (pow_nonneg x.2.1 _) (pow_nonneg (sub_nonneg.2 x.2.2) _)) (pw_integrable _ _)] at h
  exact h

lemma dirac_of_rate (h : rate Λ 3 3 = 0) : ∃ c : ENNReal, Λ = c • Measure.dirac 0 := by
  have h0 : ∀ᵐ x : unitInterval ∂Λ, x ∈ ({0} : Set unitInterval) := by
    filter_upwards [rate_eq_zero h] with x hx
    have : (x : ℝ) = 0 := by simpa using hx
    exact Set.mem_singleton_iff.2 (Subtype.ext this)
  exact ⟨Λ {0}, by rw [← Measure.restrict_singleton, Measure.restrict_eq_self_of_ae_mem h0]⟩

lemma star_of_rate {j : ℕ} (hj : 3 ≤ j) (h : rate Λ j 2 = 0) (hΛ : Λ ≠ 0) :
    (∀ n m, m < n → rate Λ n m = 0) ∧ ∀ n, 0 < rate Λ n n := by
  have h1 : ∀ᵐ x : unitInterval ∂Λ, (x : ℝ) = 1 := by
    filter_upwards [rate_eq_zero h] with x hx
    have h2 : (1 - (x : ℝ)) ^ (j - 2) = 0 := by simpa using hx
    have := (pow_eq_zero_iff (by omega)).1 h2
    linarith
  constructor
  · intro n m hm
    unfold rate
    rw [integral_eq_zero_of_ae]
    filter_upwards [h1] with x hx
    rw [hx, sub_self, zero_pow (by omega), mul_zero]; rfl
  · intro n
    have : rate Λ n n = ∫ _x : unitInterval, (1 : ℝ) ∂Λ := by
      unfold rate
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [hx]; simp
    rw [this, integral_const, smul_eq_mul, mul_one]
    have : NeZero Λ := ⟨hΛ⟩
    exact measureReal_univ_pos

omit [IsFiniteMeasure Λ] in
lemma mv_pos (hθ : 0 < θ) {f : Multiset ℕ → ℝ} {n x : ℕ} {t : Multiset ℕ} (hr : 0 < rate Λ n 2) (hx : 1 ≤ x)
    (h1 : x = 1 → 0 < f t) (h2 : ∀ m, 2 ≤ m → m ≤ x → 0 < f ((x - m + 1) ::ₘ t)) : 0 < mv Λ θ f n x t := by
  rcases Nat.lt_or_ge x 2 with h | h
  · obtain rfl : x = 1 := by omega
    rw [mv_one]; have := h1 rfl; positivity
  · rw [mv_big _ _ (by omega)]
    refine sum_pos' (fun m hm => ?_) ⟨2, mem_Icc.2 ⟨le_rfl, h⟩, ?_⟩
    · exact mul_nonneg (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _))
        (h2 m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2).le
    · have : (0 : ℝ) < (x.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos h
      exact mul_pos (mul_pos hr this) (h2 2 le_rfl h)

lemma msum_pos {c : Multiset ℕ} {f : ℕ → ℝ} (hc : c ≠ 0) (h : ∀ x ∈ c, 0 < f x) : 0 < (c.map f).sum := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
  refine lt_of_lt_of_le (h x hx) (Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem f hx))
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
  exact (h z hz).le

theorem LL_pos (hθ : 0 < θ) (hr : ∀ j, 2 ≤ j → 0 < rate Λ j 2) (h23 : rate Λ 3 2 < rate Λ 2 2) :
    ∀ N a c, a + c.sum = N → 1 ≤ a → 0 ∉ c → 0 < LL Λ θ a c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a c hN ha h0
    have hS := LL_rec (Λ := Λ) hθ a c
    have hOn : 0 ≤ OL Λ θ a c := by
      rcases Nat.lt_or_ge a 2 with h | h
      · obtain rfl : a = 1 := by omega
        rw [OL_one]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (rate_succ_le _))) (p_nonneg hθ _)
      · exact le_trans (mul_nonneg (rate_nonneg _ _) (LL_nonneg hθ _ _ _ rfl (by omega)))
          (OL_big hθ h c fun a' h1 _ => LL_nonneg hθ _ _ _ rfl h1)
    suffices 0 < totalRate Λ θ (a + 1 + c.sum) * LL Λ θ a c from
      pos_of_mul_pos_right this (totalRate_nonneg hθ _)
    rw [hS]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [Multiset.map_zero, Multiset.sum_zero, add_zero]
      rcases Nat.lt_or_ge a 2 with h | h
      · obtain rfl : a = 1 := by omega
        rw [OL_one]
        have h1 := p_one (Λ := Λ) hθ
        have e : (1 ::ₘ 0 : Multiset ℕ) = {1} := rfl
        rw [e, h1, Multiset.sum_zero, mul_one]
        exact mul_pos (by positivity) (sub_pos.2 h23)
      · refine lt_of_lt_of_le (mul_pos (hr _ (by omega)) ?_) (OL_big hθ h 0 fun a' h1 _ => LL_nonneg hθ _ _ _ rfl h1)
        exact ih (a - 1 + (0 : Multiset ℕ).sum) (by omega) (a - 1) 0 rfl (by omega) h0
    · refine add_pos_of_nonneg_of_pos hOn (msum_pos hc fun x hx => ?_)
      have hsx := Multiset.sum_erase hx
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun h => h0 (h ▸ hx)
      have h0' : 0 ∉ c.erase x := fun h => h0 (Multiset.mem_of_mem_erase h)
      refine mv_pos hθ (hr _ (by omega)) hx1 (fun h => ?_) fun m h2 hm => ?_
      · exact lt_of_lt_of_le (ih _ (by omega) a (c.erase x) rfl ha h0') (LL_move hθ a _ (by omega))
      · have e : ((x - m + 1) ::ₘ c.erase x).sum = x - m + 1 + (c.erase x).sum := Multiset.sum_cons _ _
        refine lt_of_lt_of_le (ih _ (by omega) a _ rfl ha ?_) (LL_move hθ a _ (by omega))
        rw [Multiset.mem_cons]; rintro (h | h)
        · omega
        · exact h0' h

omit [IsFiniteMeasure Λ] in
/-- Star-shaped case: a class of size at least two can grow. -/
lemma star_pos (hθ : 0 < θ) (hs : ∀ n m, m < n → rate Λ n m = 0) (hn : ∀ n, 0 < rate Λ n n) :
    ∀ N b c, c.sum = N → 0 ∉ c → 2 ≤ b → 0 < p Λ θ (b ::ₘ c) → 0 < p Λ θ ((b + 1) ::ₘ c) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro b c hN h0 hb hp
    have hR := p_rec1 (Λ := Λ) hθ (b + 1) c rfl
    suffices 0 < totalRate Λ θ (b + 1 + c.sum) * p Λ θ ((b + 1) ::ₘ c) from
      pos_of_mul_pos_right this (totalRate_nonneg hθ _)
    rw [hR]
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [Multiset.map_zero, Multiset.sum_zero, add_zero]
      rw [mv_big _ _ (by omega)]
      refine sum_pos' (fun m _ => mul_nonneg (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)) (p_nonneg hθ _))
        ⟨b + 1, mem_Icc.2 ⟨by omega, le_rfl⟩, ?_⟩
      have h1 := p_one (Λ := Λ) hθ
      have e : (1 ::ₘ 0 : Multiset ℕ) = {1} := rfl
      rw [Nat.sub_self, zero_add, e, h1, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
      exact hn _
    · have hR2 := p_rec1 (Λ := Λ) hθ b c rfl
      have hcs : 0 < c.sum := by
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
        have := Multiset.sum_erase hx
        have : x ≠ 0 := fun h => h0 (h ▸ hx)
        omega
      have big : ∀ (f : Multiset ℕ → ℝ) (n x : ℕ) (t : Multiset ℕ), x < n →
          mv Λ θ f n x t = if x = 1 then θ / 2 * f t else 0 := by
        intro f n x t hx
        unfold mv
        rw [sum_eq_zero, add_zero]
        intro m hm
        rw [hs n m (by have := (mem_Icc.1 hm).2; omega)]; ring
      have hle : ∀ x ∈ c, x < b + c.sum := fun x hx => by have := Multiset.sum_erase hx; omega
      rw [big _ _ b _ (by omega), ite_eq_right (by omega), zero_add] at hR2
      have hpos : 0 < (c.map fun x => mv Λ θ (fun u => p Λ θ (b ::ₘ u)) (b + c.sum) x (c.erase x)).sum := by
        rw [← hR2]; exact mul_pos (totalRate_pos hθ (by omega)) hp
      have hex : ∃ x ∈ c, 0 < mv Λ θ (fun u => p Λ θ (b ::ₘ u)) (b + c.sum) x (c.erase x) := by
        by_contra hcon
        push Not at hcon
        refine absurd hpos (not_lt.2 (Multiset.sum_eq_zero fun y hy => ?_).le)
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        exact le_antisymm (hcon x hx) (mv_nonneg hθ (fun _ => p_nonneg hθ _) fun _ _ _ => p_nonneg hθ _)
      obtain ⟨x, hx, hpx⟩ := hex
      rw [big _ _ x _ (hle x hx)] at hpx
      have hx1 : x = 1 := by by_contra h; rw [ite_eq_right h] at hpx; exact lt_irrefl _ hpx
      rw [ite_eq_left hx1] at hpx
      have hsx := Multiset.sum_erase hx
      have hq := ih _ (by omega) b (c.erase x) rfl (fun h => h0 (Multiset.mem_of_mem_erase h)) hb
        (pos_of_mul_pos_right hpx (by positivity))
      refine add_pos_of_nonneg_of_pos (mv_nonneg hθ (fun _ => p_nonneg hθ _) fun _ _ _ => p_nonneg hθ _) ?_
      refine lt_of_lt_of_le ?_ (Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ hx))
      · rw [big _ _ x _ (by have := hle x hx; omega), ite_eq_left hx1]
        exact mul_pos (by positivity) hq
      · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
        exact mv_nonneg hθ (fun _ => p_nonneg hθ _) fun _ _ _ => p_nonneg hθ _

theorem DD_pos (hθ : 0 < θ) (hΛ : Λ ≠ 0) (hK : ¬ ∃ c : ENNReal, Λ = c • Measure.dirac 0) {b : ℕ} (hb : 2 ≤ b)
    {c : Multiset ℕ} (h0 : 0 ∉ c) (hp : 0 < p Λ θ (b ::ₘ 1 ::ₘ c)) : 0 < DD Λ θ b c := by
  suffices h : 0 < LL Λ θ b c from pos_of_mul_pos_right (lt_of_lt_of_le h (DD_ge hθ hb c)) (totalRate_nonneg hθ _)
  by_cases hs : ∃ j, 3 ≤ j ∧ rate Λ j 2 = 0
  · obtain ⟨j, hj, hj0⟩ := hs
    obtain ⟨s1, s2⟩ := star_of_rate hj hj0 hΛ
    have hbc : 0 < p Λ θ (b ::ₘ c) := by
      rw [← AA_eq (Λ := Λ) hθ _ (b ::ₘ c) rfl (by rw [Multiset.mem_cons]; rintro (h | h); · omega
                                                  · exact h0 h)]
      unfold AA
      rw [Multiset.cons_swap 1 b]
      refine add_pos_of_pos_of_nonneg hp (Multiset.sum_nonneg fun y hy => ?_)
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
      exact p_nonneg hθ _
    have := star_pos hθ s1 s2 _ b c rfl h0 hb hbc
    unfold LL
    rw [s1 _ 2 (by omega), mul_zero, zero_mul, sub_zero]
    positivity
  · push Not at hs
    have r3 : ∀ j, 3 ≤ j → 0 < rate Λ j 2 := fun j hj => lt_of_le_of_ne (rate_nonneg _ _) (hs j hj).symm
    have r33 : 0 < rate Λ 3 3 := lt_of_le_of_ne (rate_nonneg _ _) fun h => hK (dirac_of_rate h.symm)
    have sp := rate_split (Λ := Λ) (n := 2) (j := 2) le_rfl le_rfl
    norm_num at sp
    refine LL_pos hθ (fun j hj => ?_) (by linarith) _ b c rfl (by omega) h0
    rcases Nat.lt_or_ge j 3 with h | h
    · obtain rfl : j = 2 := by omega
      have := r3 3 le_rfl
      linarith
    · exact r3 j h

end LCOAL
