import DHEQ.Defs
import DHEQ.Laplace

/-! Parseval on the cube: squares of multinomial weights as integrals (Step 5, algebra). -/

open MeasureTheory Complex
open scoped ComplexConjugate

namespace DHEQ

variable {N m : ℕ}

theorem ee_int (a b : ℕ) : ∫ t in Set.Ioc (-Real.pi) Real.pi, ee t ^ a * conj (ee t) ^ b =
    if a = b then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hpi := Real.pi_pos
  have e : ∀ t : ℝ, ee t ^ a * conj (ee t) ^ b = exp ((I * ((a : ℂ) - b)) * t) := by
    intro t
    have h1 : conj (ee t) = exp (-(I * t)) := by
      rw [ee, ← exp_conj]; congr 1; simp
    rw [h1, ee, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; ring
  simp_rw [e]
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h; simp; ring
  · have hc : I * ((a : ℂ) - b) ≠ 0 := by
      refine mul_ne_zero I_ne_zero (sub_ne_zero.2 ?_); exact_mod_cast h
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, exp_eq_exp_iff_exists_int]
    exact ⟨(a : ℤ) - b, by push_cast; ring⟩

/-- The character `e^{i k·θ}` (last coordinate dropped). -/
noncomputable def Ek (k : Idx N m) (θ : Fin N → ℝ) : ℂ := ∏ j, ee (θ j) ^ k.1 j.castSucc

theorem idx_sum (k : Idx N m) : ∑ j, k.1 j = m := (Finset.mem_piAntidiag.1 k.2).1

theorem idx_ext {k l : Idx N m} (h : ∀ j : Fin N, k.1 j.castSucc = l.1 j.castSucc) : k = l := by
  have h1 := idx_sum k
  have h2 := idx_sum l
  rw [Fin.sum_univ_castSucc] at h1 h2
  rw [Finset.sum_congr rfl fun j _ => h j] at h1
  refine Subtype.ext (funext fun j => ?_)
  refine Fin.lastCases ?_ h j
  omega

theorem Ek_int (k l : Idx N m) : ∫ θ in cube N, Ek k θ * conj (Ek l θ) =
    if k = l then ((2 * Real.pi : ℝ) : ℂ) ^ N else 0 := by
  have e : ∀ θ, Ek k θ * conj (Ek l θ) =
      ∏ j, (ee (θ j) ^ k.1 j.castSucc * conj (ee (θ j)) ^ l.1 j.castSucc) := by
    intro θ; simp only [Ek, map_prod, map_pow, Finset.prod_mul_distrib]
  simp_rw [e]
  rw [cube, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun (j : Fin N) (t : ℝ) =>
    ee t ^ k.1 j.castSucc * conj (ee t) ^ l.1 j.castSucc)]
  simp_rw [ee_int]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin N, k.1 j.castSucc ≠ l.1 j.castSucc := by
      by_contra hn; push Not at hn; exact h (idx_ext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Multinomial theorem over `Idx`. -/
theorem multi (y : Fin (N + 1) → ℂ) :
    ∑ k : Idx N m, (Nat.multinomial Finset.univ k.1 : ℂ) * ∏ j, y j ^ k.1 j = (∑ j, y j) ^ m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  exact Finset.sum_coe_sort (Finset.piAntidiag Finset.univ m)
    fun k => (Nat.multinomial Finset.univ k : ℂ) * ∏ j, y j ^ k j

/-- ... with a factor `k_i`. -/
theorem multi_mul (y : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    ∑ k : Idx N m, (Nat.multinomial Finset.univ k.1 : ℂ) * (∏ j, y j ^ k.1 j) * k.1 i =
      m * y i * (∑ j, y j) ^ (m - 1) := by
  have h1 : ∀ s : ℂ, ∑ k : Idx N m, (Nat.multinomial Finset.univ k.1 : ℂ) * (∏ j, y j ^ k.1 j) *
      (1 + s) ^ k.1 i = (∑ j, y j + s * y i) ^ m := by
    intro s
    have h := multi (m := m) fun j => y j * if j = i then 1 + s else 1
    have e1 : ∑ j, (y j * if j = i then 1 + s else 1) = ∑ j, y j + s * y i := by
      have : ∀ j, (y j * if j = i then 1 + s else 1) = y j + if j = i then s * y i else 0 := by
        intro j; split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [this, Finset.sum_add_distrib]; simp
    rw [← e1, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]; congr 1
    have e2 : ∀ j, (y j * if j = i then 1 + s else 1) ^ k.1 j =
        y j ^ k.1 j * if j = i then (1 + s) ^ k.1 i else 1 := by
      intro j; split_ifs with hj
      · subst hj; rw [mul_pow]
      · simp
    simp_rw [e2, Finset.prod_mul_distrib]
    simp
  have h2 : HasDerivAt (fun s : ℂ => ∑ k : Idx N m, (Nat.multinomial Finset.univ k.1 : ℂ) *
      (∏ j, y j ^ k.1 j) * (1 + s) ^ k.1 i)
      (∑ k : Idx N m, (Nat.multinomial Finset.univ k.1 : ℂ) * (∏ j, y j ^ k.1 j) * k.1 i) 0 := by
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    exact (((hasDerivAt_id (0 : ℂ)).const_add 1).fun_pow (k.1 i)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun s : ℂ => (∑ j, y j + s * y i) ^ m)
      (m * y i * (∑ j, y j) ^ (m - 1)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).mul_const (y i)).const_add (∑ j, y j)).fun_pow m
    refine this.congr_deriv ?_
    simp; ring
  simp_rw [h1] at h2
  exact h2.unique h3

/-- Multinomial probabilities. -/
noncomputable def bk (x : Fin (N + 1) → ℝ) (k : Idx N m) : ℝ :=
  Nat.multinomial Finset.univ k.1 * ∏ j, x j ^ k.1 j

/-- Centred and scaled coordinates. -/
noncomputable def yk (x : Fin (N + 1) → ℝ) (k : Idx N m) : Option (Fin N) → ℝ
  | none => 1
  | some i => (k.1 i.castSucc - m * x i.castSucc) / √m

theorem prod_phase (x : Fin (N + 1) → ℝ) (θ : Fin N → ℝ) (k : Idx N m) :
    ∏ j, ((x j : ℂ) * (Fin.snoc (fun i => ee (θ i)) 1 : Fin (N + 1) → ℂ) j) ^ k.1 j =
      ((∏ j, x j ^ k.1 j : ℝ) : ℂ) * Ek k θ := by
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_castSucc (fun j => (Fin.snoc (fun i => ee (θ i)) 1 : Fin (N + 1) → ℂ) j ^ k.1 j)]
  simp [Ek]

theorem sum_phase (x : Fin (N + 1) → ℝ) (θ : Fin N → ℝ) :
    ∑ j, (x j : ℂ) * (Fin.snoc (fun i => ee (θ i)) 1 : Fin (N + 1) → ℂ) j =
      psi (fun j => x j.castSucc) (x (Fin.last N)) θ := by
  rw [Fin.sum_univ_castSucc]; simp [psi, add_comm]

/-- Generating function of `b_k y_o(k)`. -/
theorem gen (n : ℕ) (x : Fin (N + 1) → ℝ) (o : Option (Fin N)) (θ : Fin N → ℝ) :
    ∑ k : Idx N (n + 1), ((bk x k * yk x k o : ℝ) : ℂ) * Ek k θ =
      psi (fun j => x j.castSucc) (x (Fin.last N)) θ ^ n *
        HH (fun j => x j.castSucc) (x (Fin.last N)) n o θ := by
  have h1 := multi (m := n + 1)
    (fun j => (x j : ℂ) * (Fin.snoc (fun i => ee (θ i)) 1 : Fin (N + 1) → ℂ) j)
  simp_rw [prod_phase, sum_phase] at h1
  cases o with
  | none =>
    simp only [yk, mul_one, HH, ← pow_succ]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => by simp only [bk]; push_cast; ring
  | some i =>
    have h2 := multi_mul (m := n + 1)
      (fun j => (x j : ℂ) * (Fin.snoc (fun i => ee (θ i)) 1 : Fin (N + 1) → ℂ) j) i.castSucc
    simp_rw [prod_phase, sum_phase] at h2
    simp only [Fin.snoc_castSucc, Nat.add_sub_cancel] at h2
    have hr : 0 < √((n + 1 : ℕ) : ℝ) := by positivity
    have hr2 : ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) + 1 := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    have hr3 : ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h3 : ∑ k : Idx N (n + 1), ((bk x k * yk x k (some i) : ℝ) : ℂ) * Ek k θ =
        (∑ k : Idx N (n + 1), (Nat.multinomial Finset.univ k.1 : ℂ) *
          (((∏ j, x j ^ k.1 j : ℝ) : ℂ) * Ek k θ) * (k.1 i.castSucc : ℂ) -
          ((n : ℂ) + 1) * x i.castSucc * ∑ k : Idx N (n + 1),
            (Nat.multinomial Finset.univ k.1 : ℂ) *
              (((∏ j, x j ^ k.1 j : ℝ) : ℂ) * Ek k θ)) / (√((n + 1 : ℕ) : ℝ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [bk, yk]; push_cast; ring
    rw [h3, h1, h2]
    have e4 : (√((n : ℝ) + 1)) = √((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    simp only [HH, e4]
    rw [div_eq_iff hr3, ← hr2]
    have e5 : ((n + 1 : ℕ) : ℂ) = ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 := by rw [hr2]; push_cast; rfl
    rw [e5, pow_succ (psi _ _ _)]
    ring

/-- **Parseval.** -/
theorem parseval (n : ℕ) (x : Fin (N + 1) → ℝ) (o o' : Option (Fin N)) :
    ∫ θ in cube N, JJ (fun j => x j.castSucc) (x (Fin.last N)) n o o' θ =
      ((2 * Real.pi : ℝ) : ℂ) ^ N *
        ((∑ k : Idx N (n + 1), bk x k ^ 2 * (yk x k o * yk x k o') : ℝ) : ℂ) := by
  have e : ∀ θ, JJ (fun j => x j.castSucc) (x (Fin.last N)) n o o' θ =
      ∑ k : Idx N (n + 1), ∑ l : Idx N (n + 1),
        ((bk x k * yk x k o : ℝ) : ℂ) * ((bk x l * yk x l o' : ℝ) : ℂ) *
          (Ek k θ * conj (Ek l θ)) := by
    intro θ
    have h2 := congrArg conj (gen n x o' θ)
    rw [map_sum] at h2
    have h3 : JJ (fun j => x j.castSucc) (x (Fin.last N)) n o o' θ =
        (psi (fun j => x j.castSucc) (x (Fin.last N)) θ ^ n *
          HH (fun j => x j.castSucc) (x (Fin.last N)) n o θ) *
        conj (psi (fun j => x j.castSucc) (x (Fin.last N)) θ ^ n *
          HH (fun j => x j.castSucc) (x (Fin.last N)) n o' θ) := by
      rw [JJ, map_mul, map_pow, mul_mul_mul_comm, ← mul_pow, mul_conj, normSq_eq_norm_sq]
      push_cast; rfl
    rw [h3, ← h2, ← gen, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, conj_ofReal]; ring
  have hc : ∀ k l : Idx N (n + 1), IntegrableOn (fun θ => Ek k θ * conj (Ek l θ)) (cube N) := by
    intro k l
    have h1 : Continuous fun θ => Ek k θ * conj (Ek l θ) := by
      have := ee_cont; unfold Ek; fun_prop
    have hs : cube N ⊆ Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi :=
      Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
    exact (h1.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hs
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hc k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l (_ : l ∈ Finset.univ) => (hc _ l).const_mul _,
    integral_const_mul, Ek_int]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

end DHEQ
