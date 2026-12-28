import LCOAL.Rate

/-! The function on block sizes given by the recursion, first with fuel, then without. -/

namespace LCOAL
open MeasureTheory Finset

/-- Total contribution to the recursion of the events inside one block of size `x`; `t` are the other block sizes. -/
noncomputable def mv (Λ : Measure unitInterval) (θ : ℝ) (f : Multiset ℕ → ℝ) (n x : ℕ) (t : Multiset ℕ) : ℝ :=
  (if x = 1 then θ / 2 * f t else 0)
    + ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * f ((x - m + 1) ::ₘ t)

noncomputable def pk (Λ : Measure unitInterval) (θ : ℝ) : ℕ → Multiset ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => if s = 0 then 1 else
      (s.map fun x => mv Λ θ (pk Λ θ k) s.sum x (s.erase x)).sum / totalRate Λ θ s.sum

/-- Probability of a given partition with block sizes `s`. -/
noncomputable def p (Λ : Measure unitInterval) (θ : ℝ) (s : Multiset ℕ) : ℝ := pk Λ θ s.sum s

variable {Λ : Measure unitInterval} {θ : ℝ}

lemma pk_def (k : ℕ) (s : Multiset ℕ) : pk Λ θ (k + 1) s = if s = 0 then 1 else
    (s.map fun x => mv Λ θ (pk Λ θ k) s.sum x (s.erase x)).sum / totalRate Λ θ s.sum := by
  rw [pk]

lemma mv_congr {f g : Multiset ℕ → ℝ} {n x : ℕ} {t t' : Multiset ℕ} (h1 : x = 1 → f t = g t')
    (h2 : ∀ m, 2 ≤ m → m ≤ x → f ((x - m + 1) ::ₘ t) = g ((x - m + 1) ::ₘ t')) :
    mv Λ θ f n x t = mv Λ θ g n x t' := by
  unfold mv
  congr 1
  · split_ifs with h
    · rw [h1 h]
    · rfl
  · refine sum_congr rfl fun m hm => ?_
    rw [h2 m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2]

lemma mv_zero (f : Multiset ℕ → ℝ) (n : ℕ) (t : Multiset ℕ) : mv Λ θ f n 0 t = 0 := by simp [mv]

lemma mv_one (f : Multiset ℕ → ℝ) (n : ℕ) (t : Multiset ℕ) : mv Λ θ f n 1 t = θ / 2 * f t := by simp [mv]

lemma mv_two (f : Multiset ℕ → ℝ) (n : ℕ) (t : Multiset ℕ) :
    mv Λ θ f n 2 t = rate Λ n 2 * f (1 ::ₘ t) := by simp [mv]

lemma mv_big (f : Multiset ℕ → ℝ) (n : ℕ) {x : ℕ} (hx : x ≠ 1) (t : Multiset ℕ) :
    mv Λ θ f n x t = ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * f ((x - m + 1) ::ₘ t) := by
  simp [mv, hx]

lemma mv_cons (f : Multiset ℕ → ℝ) (n x a : ℕ) (t : Multiset ℕ) :
    mv Λ θ f n x (a ::ₘ t) = mv Λ θ (fun u => f (a ::ₘ u)) n x t :=
  by unfold mv; simp only [Multiset.cons_swap a]

lemma mv_lin (f g : Multiset ℕ → ℝ) (α β : ℝ) (n x : ℕ) (t : Multiset ℕ) :
    mv Λ θ (fun u => α * f u - β * g u) n x t = α * mv Λ θ f n x t - β * mv Λ θ g n x t := by
  unfold mv
  have : ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * (α * f ((x - m + 1) ::ₘ t) - β * g ((x - m + 1) ::ₘ t))
      = α * ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * f ((x - m + 1) ::ₘ t)
        - β * ∑ m ∈ Icc 2 x, rate Λ n m * (x.choose m : ℝ) * g ((x - m + 1) ::ₘ t) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [this]
  split_ifs <;> ring

lemma mv_nonneg (hθ : 0 < θ) {f : Multiset ℕ → ℝ} {n x : ℕ} {t : Multiset ℕ} (h1 : x = 1 → 0 ≤ f t)
    (h2 : ∀ m, 2 ≤ m → m ≤ x → 0 ≤ f ((x - m + 1) ::ₘ t)) : 0 ≤ mv Λ θ f n x t := by
  unfold mv
  refine add_nonneg ?_ (sum_nonneg fun m hm => ?_)
  · split_ifs with h
    · have := h1 h; positivity
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)) (h2 m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2)

lemma pk_nonneg (hθ : 0 < θ) : ∀ k s, 0 ≤ pk Λ θ k s := by
  intro k
  induction k with
  | zero => intro s; rw [pk]; split_ifs <;> norm_num
  | succ k ih =>
    intro s
    rw [pk_def]
    split_ifs
    · norm_num
    · refine div_nonneg (Multiset.sum_nonneg fun y hy => ?_) (totalRate_nonneg hθ _)
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
      exact mv_nonneg hθ (fun _ => ih _) fun _ _ _ => ih _

lemma p_nonneg (hθ : 0 < θ) (s : Multiset ℕ) : 0 ≤ p Λ θ s := pk_nonneg hθ _ _

lemma pk_succ (k : ℕ) : ∀ s : Multiset ℕ, s.sum ≤ k → pk Λ θ (k + 1) s = pk Λ θ k s := by
  induction k with
  | zero =>
    intro s hs
    rw [pk_def, pk]
    split_ifs with h
    · rfl
    · rw [Multiset.sum_eq_zero, zero_div]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have := Multiset.sum_erase hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact mv_zero _ _ _
  | succ k ih =>
    intro s hs
    rw [pk_def (k + 1), pk_def k]
    split_ifs with h
    · rfl
    · congr 2
      refine Multiset.map_congr rfl fun x hx => ?_
      have := Multiset.sum_erase hx
      refine mv_congr (fun h => ih _ (by omega)) fun m h2 hm => ih _ ?_
      rw [Multiset.sum_cons]; omega

lemma pk_eq {k : ℕ} {s : Multiset ℕ} (h : s.sum ≤ k) : pk Λ θ k s = p Λ θ s := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [pk_succ k s hk, ih]

lemma p_zero : p Λ θ 0 = 1 := by simp [p, pk]

/-- The recursion (R). -/
lemma p_rec (hθ : 0 < θ) {s : Multiset ℕ} (hs : s ≠ 0) {n : ℕ} (hn : s.sum = n) :
    totalRate Λ θ n * p Λ θ s = (s.map fun x => mv Λ θ (p Λ θ) n x (s.erase x)).sum := by
  subst hn
  have e : p Λ θ s = (s.map fun x => mv Λ θ (p Λ θ) s.sum x (s.erase x)).sum / totalRate Λ θ s.sum := by
    rw [← pk_eq (Nat.le_succ s.sum), pk_def, if_neg hs]
    congr 2
    refine Multiset.map_congr rfl fun x hx => ?_
    have := Multiset.sum_erase hx
    refine mv_congr (fun h => pk_eq (by omega)) fun m h2 hm => pk_eq ?_
    rw [Multiset.sum_cons]; omega
  rcases Nat.eq_zero_or_pos s.sum with h0 | h0
  · rw [Multiset.sum_eq_zero (s := s.map _)]
    · rw [h0]; simp [totalRate]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have := Multiset.sum_erase hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact mv_zero _ _ _
  · rw [e, mul_div_cancel₀]
    exact (totalRate_pos hθ h0.ne').ne'

lemma p_rec1 (hθ : 0 < θ) (a : ℕ) (c : Multiset ℕ) {n : ℕ} (hn : a + c.sum = n) :
    totalRate Λ θ n * p Λ θ (a ::ₘ c) = mv Λ θ (p Λ θ) n a c
      + (c.map fun x => mv Λ θ (fun u => p Λ θ (a ::ₘ u)) n x (c.erase x)).sum := by
  rw [p_rec hθ (Multiset.cons_ne_zero) (by rw [Multiset.sum_cons, hn]), Multiset.map_cons, Multiset.sum_cons,
    Multiset.erase_cons_head]
  congr 2
  refine Multiset.map_congr rfl fun x hx => ?_
  rw [Multiset.erase_cons_tail_of_mem hx, mv_cons]

lemma p_rec2 (hθ : 0 < θ) (a b : ℕ) (c : Multiset ℕ) {n : ℕ} (hn : a + b + c.sum = n) :
    totalRate Λ θ n * p Λ θ (a ::ₘ b ::ₘ c) = mv Λ θ (p Λ θ) n a (b ::ₘ c) + mv Λ θ (p Λ θ) n b (a ::ₘ c)
      + (c.map fun x => mv Λ θ (fun u => p Λ θ (a ::ₘ b ::ₘ u)) n x (c.erase x)).sum := by
  rw [p_rec1 hθ a _ (by rw [Multiset.sum_cons, ← add_assoc, hn]), Multiset.map_cons, Multiset.sum_cons,
    Multiset.erase_cons_head, ← mv_cons, add_assoc]
  congr 3
  refine Multiset.map_congr rfl fun x hx => ?_
  rw [Multiset.erase_cons_tail_of_mem hx, mv_cons]

lemma p_one (hθ : 0 < θ) : p Λ θ {1} = 1 := by
  have h := p_rec1 (Λ := Λ) hθ 1 0 (n := 1) (by simp)
  rw [mv_one, p_zero] at h
  have e : totalRate Λ θ 1 = θ / 2 := by simp [totalRate]
  simp only [e, Multiset.map_zero, Multiset.sum_zero, add_zero] at h
  exact mul_left_cancel₀ (by positivity : θ / 2 ≠ 0) h

/-- Combine the moves in the common part of two recursions. -/
lemma sum_lin (f g : Multiset ℕ → ℝ) (α β : ℝ) (n : ℕ) (c : Multiset ℕ) :
    (c.map fun x => mv Λ θ (fun u => α * f u - β * g u) n x (c.erase x)).sum
      = α * (c.map fun x => mv Λ θ f n x (c.erase x)).sum - β * (c.map fun x => mv Λ θ g n x (c.erase x)).sum := by
  simp only [mv_lin]
  rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]

end LCOAL
