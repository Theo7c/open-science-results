import DHEQ.Parts

/-! Step 7: the density at `t → 0`, and no bound uniform in `t`. -/

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace DHEQ

variable {N n : ℕ}

/-- `∏ t_l^{2 k_l}`. -/
noncomputable def pw {m : ℕ} (k : Idx N m) (t : Fin N → ℝ) : ℝ := ∏ l, t l ^ (2 * k.1 l.castSucc)

theorem Wt_lg {m : ℕ} (k : Idx N m) {t : Fin N → ℝ} (ht : t ∈ orth N) :
    Wt ak ck k (lg t) = ck k * pw k t := by
  rw [Wt, exp_ak, Fin.prod_univ_castSucc]
  simp only [zz, Fin.snoc_castSucc, Fin.snoc_last, Real.exp_zero, one_pow, mul_one, pw]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have h := congrFun (ex_lg ht) l
  simp only [ex] at h
  rw [pow_mul]; congr 1
  rw [← h, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Dividing by a smaller monomial and letting `t → 0`. -/
theorem pw_lim {m : ℕ} (k : Idx N m) (e : Fin N → ℕ) (he : ∀ l, e l ≤ 2 * k.1 l.castSucc) :
    Tendsto (fun t => pw k t / ∏ l, t l ^ e l) (𝓝[orth N] 0)
      (𝓝 (if ∀ l, 2 * k.1 l.castSucc = e l then 1 else 0)) := by
  have hc : Continuous fun t : Fin N → ℝ => ∏ l, t l ^ (2 * k.1 l.castSucc - e l) := by fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := orth N))
  have h0 : ∏ l, (0 : Fin N → ℝ) l ^ (2 * k.1 l.castSucc - e l) =
      if ∀ l, 2 * k.1 l.castSucc = e l then 1 else 0 := by
    split_ifs with hk
    · exact Finset.prod_eq_one fun l _ => by rw [hk l, Nat.sub_self, pow_zero]
    · obtain ⟨l, hl⟩ := not_forall.1 hk
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      have := he l
      exact zero_pow (by omega)
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [pw, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun l _ => (pow_sub₀ _ (ht l).ne' (he l)).trans (div_eq_mul_inv _ _).symm

theorem prod_single (t : Fin N → ℝ) (i : Fin N) : ∏ l, t l ^ (Pi.single i 1 : Fin N → ℕ) l = t i := by
  rw [Finset.prod_eq_single i] <;> simp +contextual [Pi.single_apply]

/-- First moments, divided by `t_i`. -/
theorem first_lim {m : ℕ} (i : Fin N) : Tendsto (fun t => (∑ k : Idx N m, ak k i * (ck k * pw k t)) / t i)
    (𝓝[orth N] 0) (𝓝 0) := by
  simp_rw [Finset.sum_div]
  rw [show (0 : ℝ) = ∑ k : Idx N m, 0 by simp]
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hk : k.1 i.castSucc = 0
  · simp only [ak, hk, Nat.cast_zero, zero_mul, zero_div]; exact tendsto_const_nhds
  · have h := (pw_lim k (Pi.single i 1) fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp; omega
      · simp [h]).const_mul (ak k i * ck k)
    rw [if_neg fun h => by have := h i; rw [Pi.single_eq_same] at this; omega, mul_zero] at h
    refine h.congr fun t => ?_
    rw [prod_single]; ring

theorem up_eq {k : Idx N (n + 1)} {i : Fin N} (h : ∀ l : Fin N, k.1 l.castSucc = if l = i then 1 else 0) :
    k = up i.castSucc (k0 N n) := by
  have hs := idx_sum' k
  rw [Fin.sum_univ_castSucc] at hs
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  refine Subtype.ext (funext fun j => ?_)
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp [up, k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne']; omega
  · rw [h]; simp [up, k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne]

theorem up_apply (i l : Fin N) : (up i.castSucc (k0 N n)).1 l.castSucc = if l = i then 1 else 0 := by
  simp [up, k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne]

theorem ck_up (i : Fin N) : ck (up i.castSucc (k0 N n)) = ((n : ℝ) + 1) ^ 2 := by
  have h := mult_step (k0 N n).1 i.castSucc (idx_sum' (k0 N n))
  have h0 : (k0 N n).1 i.castSucc = 0 := by simp [k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne]
  have h1 := ck_k0 (N := N) n
  rw [h0] at h
  simp only [Nat.cast_zero, zero_add, one_mul] at h
  change (Nat.multinomial Finset.univ ((k0 N n).1 + Pi.single i.castSucc 1) : ℝ) ^ 2 = _
  rw [h, mul_pow]
  change ((n : ℝ) + 1) ^ 2 * ck (k0 N n) = _
  rw [h1, mul_one]

/-- Second moments, divided by `t_i t_j`. -/
theorem second_lim (i j : Fin N) :
    Tendsto (fun t => (∑ k : Idx N (n + 1), ak k i * ak k j * (ck k * pw k t)) / (t i * t j))
      (𝓝[orth N] 0) (𝓝 (if i = j then ((n : ℝ) + 1) ^ 2 else 0)) := by
  simp_rw [Finset.sum_div]
  have hs : (if i = j then ((n : ℝ) + 1) ^ 2 else 0) = ∑ k : Idx N (n + 1),
      if k = up i.castSucc (k0 N n) then (if i = j then ((n : ℝ) + 1) ^ 2 else 0) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ]; simp
  rw [hs]
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hk : k.1 i.castSucc = 0 ∨ k.1 j.castSucc = 0
  · have h1 : (if k = up i.castSucc (k0 N n) then
        (if i = j then ((n : ℝ) + 1) ^ 2 else 0) else 0) = 0 := by
      split_ifs with h2 h3
      · subst h3; rw [h2, up_apply] at hk; simp at hk
      · rfl
      · rfl
    rw [h1]
    have h2 : ak k i * ak k j = 0 := by
      rcases hk with h | h <;> simp [ak, h]
    simp only [h2, zero_mul, zero_div]; exact tendsto_const_nhds
  · rw [not_or] at hk
    have h := (pw_lim k (Pi.single i 1 + Pi.single j 1) fun l => by
      have a1 : l ≠ i ∨ 1 ≤ k.1 l.castSucc := or_iff_not_imp_left.2 fun h => by
        rw [not_not.1 h]; omega
      have a2 : l ≠ j ∨ 1 ≤ k.1 l.castSucc := or_iff_not_imp_left.2 fun h => by
        rw [not_not.1 h]; omega
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> omega).const_mul (ak k i * ak k j * ck k)
    have hv : ak k i * ak k j * ck k * (if ∀ l, 2 * k.1 l.castSucc =
        (Pi.single i 1 + Pi.single j 1 : Fin N → ℕ) l then 1 else 0) =
        if k = up i.castSucc (k0 N n) then (if i = j then ((n : ℝ) + 1) ^ 2 else 0) else 0 := by
      by_cases hij : i = j
      · subst hij
        by_cases hu : k = up i.castSucc (k0 N n)
        · rw [if_pos hu, if_pos rfl, hu, ck_up, if_pos fun l => by
            rw [up_apply, Pi.add_apply, Pi.single_apply]; split_ifs <;> rfl]
          simp [ak, up_apply]
        · rw [if_neg hu, if_neg fun h => hu (up_eq fun l => by
            have := h l
            rw [Pi.add_apply, Pi.single_apply] at this
            split_ifs at this ⊢ <;> omega), mul_zero]
      · rw [if_neg fun h => by
          have := h i
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
          omega, mul_zero, if_neg hij, ite_self]
    rw [hv] at h
    refine h.congr fun t => ?_
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single]
    ring

theorem Z_lim (m : ℕ) : Tendsto (fun t => ∑ k : Idx N m, ck k * pw k t) (𝓝[orth N] 0) (𝓝 1) := by
  have hs : (1 : ℝ) = ∑ k : Idx N m, if k = k0 N m then 1 else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ]; simp
  rw [hs]
  refine tendsto_finsetSum _ fun k _ => ?_
  have h := (pw_lim k 0 fun l => Nat.zero_le _).const_mul (ck k)
  have hv : ck k * (if ∀ l, 2 * k.1 l.castSucc = (0 : Fin N → ℕ) l then 1 else 0) =
      if k = k0 N m then 1 else 0 := by
    by_cases hu : k = k0 N m
    · rw [if_pos hu, if_pos fun l => by simp [hu, k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne],
        hu, ck_k0, mul_one]
    · rw [if_neg hu, if_neg fun h => hu ?_, mul_zero]
      have h0 : ∀ l : Fin N, k.1 l.castSucc = 0 := fun l => by have := h l; simpa using this
      have hs := idx_sum' k
      rw [Fin.sum_univ_castSucc] at hs
      simp only [h0, Finset.sum_const_zero, zero_add] at hs
      refine Subtype.ext (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [k0, hs]
      · rw [h0]; simp [k0, Pi.single_apply, (Fin.castSucc_lt_last _).ne]
  rw [hv] at h
  exact h.congr fun t => by simp

/-- `L_ij(t) = Cov_ij / (t_i t_j)`. -/
noncomputable def Lt (n : ℕ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal (fun i => (t i)⁻¹) * Cv (n + 1) (lg t) * diagonal (fun i => (t i)⁻¹)

theorem Lt_lim : Tendsto (Lt (N := N) n) (𝓝[orth N] 0)
    (𝓝 (diagonal fun _ => ((n : ℝ) + 1) ^ 2)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hZ := Z_lim (N := N) (n + 1)
  have h := ((second_lim (n := n) i j).div hZ one_ne_zero).sub
    (((first_lim (m := n + 1) i).div hZ one_ne_zero).mul ((first_lim (m := n + 1) j).div hZ one_ne_zero))
  rw [div_one, zero_div, zero_mul, sub_zero] at h
  rw [diagonal_apply]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi := (ht i).ne'
  have hj := (ht j).ne'
  have e : ∀ k : Idx N (n + 1), Wt ak ck k (lg t) = ck k * pw k t := fun k => Wt_lg k ht
  simp only [Lt, diagonal_mul, mul_diagonal, Cv, Cov, of_apply, mu, Zf, e, Pi.div_apply]
  field_simp

theorem Fd_Lt {t : Fin N → ℝ} (ht : t ∈ orth N) : Fd N (n + 2) t = kap N * √(Lt n t).det := by
  have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have h : (Lt n t).det = (Cv (n + 1) (lg t)).det / (∏ i, t i) ^ 2 := by
    rw [Lt, det_mul, det_mul, det_diagonal, Finset.prod_inv_distrib]
    field_simp
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hP.le, Fd, mul_div_assoc]
  rfl

theorem Fd_zero : Tendsto (Fd N (n + 2)) (𝓝[orth N] 0) (𝓝 (kap N * ((n : ℝ) + 1) ^ N)) := by
  have h := ((((continuous_id.matrix_det).sqrt).tendsto _).comp (Lt_lim (N := N) (n := n))).const_mul
    (kap N)
  have e : √(id (diagonal fun _ : Fin N => ((n : ℝ) + 1) ^ 2)).det = ((n : ℝ) + 1) ^ N := by
    rw [id, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Fd_Lt ht).symm

instance orth_neBot : (𝓝[orth N] (0 : Fin N → ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have : orth N = Set.pi Set.univ fun _ => Set.Ioi 0 := by ext; simp [orth]
  rw [this, closure_pi_set]
  intro i _
  rw [closure_Ioi]; exact Set.self_mem_Ici

theorem step7 (hN : 1 ≤ N) {cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞}
    (H : ∀ d A, MeasurableSet A → cnt d A = ∫⁻ z in ex ⁻¹' A, dz N d z) : Step7 N cnt := by
  intro f hf
  have hk := kap_pos N
  have h0 : ∀ n : ℕ, Tendsto (f (n + 2)) (𝓝[orth N] 0) (𝓝 (kap N * ((n : ℝ) + 1) ^ N)) := fun n => by
    refine Fd_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hf _ (by omega)).unique (Fd_density H _) ht).symm
  constructor
  · intro d hd
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    rw [two_sub]; exact h0 n
  · rintro ⟨C, hC⟩
    let n := ⌈(C / kap N) ^ 2⌉₊
    have hn : (C / kap N) ^ 2 ≤ n := Nat.le_ceil _
    have h1 : kap N * ((n : ℝ) + 1) ^ N ≤ C * √((n : ℝ) + 1) ^ N := by
      refine le_of_tendsto (h0 n) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hC (n + 2) (by omega) t ht
      rwa [two_sub, rpow_half (by positivity)] at this
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have hs1 : 1 ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set s := √((n : ℝ) + 1)
    have hsN : 0 < s ^ N := by positivity
    rw [← hs, ← pow_mul, mul_comm 2 N, pow_mul, sq, ← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 hsN
    have h3 : s ≤ C / kap N := by
      rw [le_div_iff₀ hk]
      have : s ≤ s ^ N := le_self_pow₀ hs1 (by omega)
      nlinarith
    nlinarith

end DHEQ
