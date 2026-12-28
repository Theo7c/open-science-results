import Mathlib
import XYGIN.Rep

/-! The trace identity (2.2) of the written proof. -/

namespace XYGIN

open Matrix Kronecker MvPolynomial

theorem card_D (k n : ℕ) (h : k ≤ n) : Fintype.card (D T2 k n) = (n - k + 3).choose 3 := by
  rw [Fintype.card_of_subtype ((Finset.univ : Finset T2).finsuppAntidiag (n - k))
    (fun m => by rw [Finset.mem_finsuppAntidiag]; simp only [Finset.subset_univ, and_true]; change ∑ q, m q = n - k ↔ ∑ q, m q + k = n; omega),
    Finset.card_finsuppAntidiag_nat_eq_choose]
  have : (Finset.univ : Finset T2).card + (n - k) - 1 = (n - k) + 3 := by simp; omega
  rw [this, Nat.choose_symm_add]

theorem card_D_empty (k n : ℕ) (h : n < k) : Fintype.card (D T2 k n) = 0 := by
  rw [Fintype.card_eq_zero_iff]; exact ⟨fun m => by have := m.2; omega⟩

theorem choose2 (k : ℕ) : (k + 1).choose 2 * 2 = (k + 1) * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, add_mul, ih]; ring

theorem card_id (n : ℕ) : Fintype.card (D T2 0 n) = (n + 1) * (n + 1) + Fintype.card (D T2 2 n) := by
  rw [card_D 0 n (Nat.zero_le _)]
  rcases lt_or_ge n 2 with h | h
  · rw [card_D_empty 2 n h]; interval_cases n <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [card_D 2 _ h]
    have e1 : 2 + k - 0 + 3 = k + 3 + 1 + 1 := by omega
    have e2 : 2 + k - 2 + 3 = k + 3 := by omega
    rw [e1, e2, Nat.choose_succ_succ' (k + 3 + 1) 2, Nat.choose_succ_succ' (k + 3) 2, Nat.choose_succ_succ' (k + 3) 1,
      Nat.choose_one_right]
    have := choose2 (k + 2)
    nlinarith

theorem io_inj {σ : Type} [Fintype σ] [DecidableEq σ] {k n : ℕ} : Function.Injective (io σ k n) :=
  fun a b hab => by rw [← pr_io a, hab, pr_io]

/-- Multiplication by the quadric, from degree `n - 2` to degree `n`. -/
noncomputable def Qm (n : ℕ) : (D T2 2 n → ℂ) →ₗ[ℂ] (D T2 0 n → ℂ) :=
  pr T2 0 n ∘ₗ LinearMap.mulLeft ℂ QQ ∘ₗ io T2 2 n

theorem io_Qm (n : ℕ) (v) : io T2 0 n (Qm n v) = QQ * io T2 2 n v := io_pr (QQ_HD n (io_mem v))

theorem Qm_inj (n : ℕ) : LinearMap.ker (Qm n) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro a b hab
  have := congrArg (io T2 0 n) hab
  rw [io_Qm, io_Qm] at this
  exact io_inj (mul_left_cancel₀ QQ_ne this)

theorem Phi_surj (n : ℕ) : LinearMap.range (Phi n ∘ₗ io T2 0 n) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin (n + 1) × Fin (n + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have ha := a.2
  have hb := b.2
  let c := min (a : ℕ) b
  let m : T2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => ![![n - max (a : ℕ) b, b - c], ![a - c, c]] q.1 q.2
  have m00 : m (0, 0) = n - max (a : ℕ) b := rfl
  have m01 : m (0, 1) = b - c := rfl
  have m10 : m (1, 0) = a - c := rfl
  have m11 : m (1, 1) = c := rfl
  have hm : ∑ q, m q + 0 = n := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, m00, m01, m10, m11, c]; omega
  have h1 : ix m = a := by simp only [ix, m10, m11, c]; omega
  have h2 : iy m = b := by simp only [iy, m01, m11, c]; omega
  refine ⟨(cf n a * cf n b)⁻¹ • Pi.single ⟨m, hm⟩ 1, ?_⟩
  rw [map_smul, LinearMap.comp_apply, io_single, Phi_monomial, h1, h2]
  funext p
  have ca := cf_ne n a
  have cb := cf_ne n b
  simp only [Pi.basisFun_apply, Pi.smul_apply, pv, ev, smul_eq_mul, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
  by_cases h3 : (p.1 : ℕ) = a <;> by_cases h4 : (p.2 : ℕ) = b <;> simp [h3, h4]
  field_simp

theorem Phi_ker (n : ℕ) : LinearMap.ker (Phi n ∘ₗ io T2 0 n) = LinearMap.range (Qm n) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, io_Qm, Phi_QQ]
  · have h1 := LinearMap.finrank_range_add_finrank_ker (Phi n ∘ₗ io T2 0 n)
    have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 (Qm_inj n))
    rw [Phi_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_id] at h1
    rw [h2, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    omega

/-- `Tr` over two spins `n/2` = trace on degree `n` minus trace on degree `n - 2`. -/
theorem trace_identity (n : ℕ) (w : List (Fin 3 × ℂ × ℂ)) :
    (w.map (lett n)).prod.trace = ptr 0 n (w.map (lett 1)) - ptr 2 n (w.map (lett 1)) := by
  have := trace_exact (cut 0 n (wop (w.map (lett 1)))) (Matrix.toLin' (w.map (lett n)).prod)
    (cut 2 n (wop (w.map (lett 1)))) (Phi n ∘ₗ io T2 0 n) (Qm n) (Phi_surj n) (Qm_inj n) (Phi_ker n) ?_ ?_
  · rw [Matrix.trace_toLin'_eq] at this
    rw [ptr, ptr, this]; ring
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [io_cut fun p hp => wop_HD _ hp, Phi_wop n w (io_mem v)]
  · refine LinearMap.ext fun v => io_inj ?_
    simp only [LinearMap.comp_apply]
    rw [io_cut fun p hp => wop_HD _ hp, io_Qm, io_Qm, io_cut fun p hp => wop_HD _ hp, wop_mul]
    intro T hT
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hT
    exact der_QQ l

end XYGIN
