import LCOAL.Ineq

/-! Equality for Kingman's coalescent. -/

namespace LCOAL
open MeasureTheory Finset

variable {Λ : Measure unitInterval} {θ : ℝ}

lemma rate_dirac (c : ENNReal) (b m : ℕ) :
    rate (c • Measure.dirac 0) b m = c.toReal * (0 : ℝ) ^ (m - 2) := by
  unfold rate
  rw [integral_smul_measure, integral_dirac]
  simp

lemma mv_eq_zero {f : Multiset ℕ → ℝ} {n x : ℕ} {t : Multiset ℕ} (h1 : x = 1 → f t = 0)
    (h2 : ∀ m, 2 ≤ m → m ≤ x → f ((x - m + 1) ::ₘ t) = 0) : mv Λ θ f n x t = 0 := by
  rw [mv_congr (g := fun _ => 0) (t' := t) h1 h2]; simp [mv]

lemma mv_king {κ : ℝ} (h2 : ∀ b, rate Λ b 2 = κ) (h3 : ∀ b m, 3 ≤ m → rate Λ b m = 0)
    (f : Multiset ℕ → ℝ) (n k : ℕ) (t : Multiset ℕ) :
    mv Λ θ f n (k + 2) t = κ * (((k : ℝ) + 2) * (k + 1) / 2) * f ((k + 1) ::ₘ t) := by
  rw [mv_big _ _ (by omega), sum_eq_single_of_mem 2 (mem_Icc.2 ⟨le_rfl, by omega⟩), h2, Nat.cast_choose_two]
  · rw [show k + 2 - 2 + 1 = k + 1 by omega]
    push_cast; ring
  · intro m hm hne
    have := (mem_Icc.1 hm).1
    rw [h3 n m (by omega)]; ring

lemma LL_king (hθ : 0 < θ) {κ : ℝ} (h2 : ∀ b, rate Λ b 2 = κ) (h3 : ∀ b m, 3 ≤ m → rate Λ b m = 0) :
    ∀ N a c, a + c.sum = N → 1 ≤ a → LL Λ θ a c = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a c hN ha
    have hS := LL_rec (Λ := Λ) hθ a c
    rw [Multiset.sum_eq_zero (s := (Multiset.map _ c : Multiset ℝ))] at hS
    · have hO : OL Λ θ a c = 0 := by
        rcases Nat.lt_or_ge a 2 with h | h
        · obtain rfl : a = 1 := by omega
          rw [OL_one, h2, h2]; ring
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
          have := ih (k + 1 + c.sum) (by omega) (k + 1) c rfl (by omega)
          unfold LL at this
          unfold OL
          rw [h2] at this ⊢
          rw [show k + 2 + 1 = (k + 1) + 2 by ring, mv_king h2 h3, mv_king h2 h3]
          push_cast at this ⊢
          linear_combination κ * ((k : ℝ) + 2) ^ 2 / 2 * this
      rw [hO, add_zero] at hS
      exact (mul_eq_zero.1 hS).resolve_left (totalRate_pos hθ (by omega)).ne'
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have hsx := Multiset.sum_erase hx
      have key : ∀ u : Multiset ℕ, u.sum < c.sum → θ / 2 * p Λ θ ((a + 1) ::ₘ u)
          - a / 2 * rate Λ (a + 1 + c.sum + 1) 2 * p Λ θ (a ::ₘ 1 ::ₘ u) = 0 := by
        intro u hu
        have := ih (a + u.sum) (by omega) a u rfl ha
        unfold LL at this
        rwa [h2] at this ⊢
      exact mv_eq_zero (fun _ => key _ (by omega)) fun m _ _ => key _ (by rw [Multiset.sum_cons]; omega)

lemma DD_king (hθ : 0 < θ) {κ : ℝ} (h2 : ∀ b, rate Λ b 2 = κ) (h3 : ∀ b m, 3 ≤ m → rate Λ b m = 0) :
    ∀ N a c, a + c.sum = N → 1 ≤ a → DD Λ θ a c = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a c hN ha
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      exact DD_one c
    have hS := DD_rec (Λ := Λ) hθ a c
    rw [Multiset.sum_eq_zero (s := (Multiset.map _ c : Multiset ℝ))] at hS
    · have hO : OD Λ θ a c = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
        have i1 := ih (k + 1 + c.sum) (by omega) (k + 1) c rfl (by omega)
        have i2 := LL_king hθ h2 h3 _ (k + 2) c rfl (by omega)
        unfold DD at i1
        unfold LL at i2
        unfold OD
        rw [h2] at i2 ⊢
        rw [show k + 2 + 1 = (k + 1) + 2 by ring] at i2 ⊢
        rw [mv_king h2 h3, mv_king h2 h3]
        push_cast at i1 i2 ⊢
        linear_combination i2 + κ * ((k : ℝ) + 2) ^ 2 / 2 * i1
      rw [hO, add_zero] at hS
      exact (mul_eq_zero.1 hS).resolve_left (totalRate_pos hθ (by omega)).ne'
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have hsx := Multiset.sum_erase hx
      have key : ∀ u : Multiset ℕ, u.sum < c.sum → 1 * p Λ θ ((a + 1) ::ₘ 1 ::ₘ u)
          - a * p Λ θ (a ::ₘ 2 ::ₘ u) = 0 := by
        intro u hu
        have := ih (a + u.sum) (by omega) a u rfl ha
        unfold DD at this
        rwa [one_mul]
      exact mv_eq_zero (fun _ => key _ (by omega)) fun m _ _ => key _ (by rw [Multiset.sum_cons]; omega)

theorem DD_dirac (hθ : 0 < θ) (c : ENNReal) {b : ℕ} (hb : 1 ≤ b) (s : Multiset ℕ) :
    DD (c • Measure.dirac 0) θ b s = 0 := by
  refine DD_king hθ (κ := c.toReal) (fun b => by rw [rate_dirac]; simp) (fun b m hm => ?_) _ b s rfl hb
  rw [rate_dirac, zero_pow (by omega), mul_zero]

end LCOAL
