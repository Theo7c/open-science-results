import Mathlib
import XYGIN.PTrace
import XYGIN.OneSpin
import XYGIN.Exact

/-! Two spins `n/2` as a quotient of the degree `n` polynomials in four variables (Lemma 1 of the written proof). -/

namespace XYGIN

open Matrix Kronecker MvPolynomial

abbrev T2 := Fin 2 × Fin 2

theorem sum4 {M : Type} [AddCommMonoid M] (f : T2 → M) :
    ∑ q, f q = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Number of factors `x₁` and `y₁`. -/
def ix (m : T2 →₀ ℕ) : ℕ := m (1, 0) + m (1, 1)
def iy (m : T2 →₀ ℕ) : ℕ := m (0, 1) + m (1, 1)

/-- The product vector of two one-spin vectors. -/
def pv {α : Type} (u v : α → ℂ) : α × α → ℂ := fun p => u p.1 * v p.2

/-- The map `z_{ab} ↦ x_a y_b`, followed by the normalisation. -/
noncomputable def Phi (n : ℕ) : MvPolynomial T2 ℂ →ₗ[ℂ] (Fin (n + 1) × Fin (n + 1) → ℂ) :=
  (basisMonomials T2 ℂ).constr ℂ fun m => pv (ev n (ix m)) (ev n (iy m))

theorem Phi_monomial (n : ℕ) (m : T2 →₀ ℕ) : Phi n (monomial m 1) = pv (ev n (ix m)) (ev n (iy m)) := by
  have := (basisMonomials T2 ℂ).constr_basis ℂ (fun m => pv (ev n (ix m)) (ev n (iy m))) m
  rwa [coe_basisMonomials] at this

/-- One-site letters at spin `n/2`: `a Sⁱ ⊗ 1 + b 1 ⊗ Sⁱ`. -/
noncomputable def lett (n : ℕ) (l : Fin 3 × ℂ × ℂ) : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  l.2.1 • (spin n l.1 ⊗ₖ 1) + l.2.2 • (1 ⊗ₖ spin n l.1)

theorem kron_left_pv {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (u v : α → ℂ) :
    (M ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ pv u v = pv (M *ᵥ u) v := by
  funext p
  simp only [Matrix.mulVec, dotProduct, pv, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]

theorem kron_right_pv {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (u v : α → ℂ) :
    ((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ pv u v = pv u (M *ᵥ v) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, pv, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p.1] <;> simp +contextual [eq_comm, mul_left_comm]

/-- Moving one quantum. -/
theorem mv (n : ℕ) (m : T2 →₀ ℕ) (q p : T2) (a b : ℕ)
    (h : m q ≠ 0 → ix (m - Finsupp.single q 1 + Finsupp.single p 1) = a ∧
      iy (m - Finsupp.single q 1 + Finsupp.single p 1) = b) (c : ℂ) :
    ((m q : ℂ) * c) • Phi n (monomial (m - Finsupp.single q 1 + Finsupp.single p 1) 1) =
      ((m q : ℂ) * c) • pv (ev n a) (ev n b) := by
  by_cases h0 : m q = 0
  · simp [h0]
  · rw [Phi_monomial, (h h0).1, (h h0).2]

theorem der4 (n : ℕ) (m : T2 →₀ ℕ) (T : Matrix T2 T2 ℂ) : Phi n (der T (monomial m 1)) =
    ∑ q, ∑ p, ((m q : ℂ) * T p q) • Phi n (monomial (m - Finsupp.single q 1 + Finsupp.single p 1) 1) := by
  rw [der_monomial]; simp only [map_sum, map_smul]

theorem Phi_left (n : ℕ) (m : T2 →₀ ℕ) (hm : ∑ q, m q = n) (i : Fin 3) :
    Phi n (der (spin 1 i ⊗ₖ 1) (monomial m 1)) = (spin n i ⊗ₖ 1) *ᵥ Phi n (monomial m 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hm
  rw [Phi_monomial, kron_left_pv, spin_ev n (ix m) (m (0, 0) + m (0, 1)) (by simp only [ix]; omega), der4]
  rw [sum4, sum4, sum4, sum4, sum4]
  rw [mv n m (0, 0) (0, 0) (ix m) (iy m), mv n m (0, 0) (1, 0) (ix m + 1) (iy m),
    mv n m (0, 1) (0, 1) (ix m) (iy m), mv n m (0, 1) (1, 1) (ix m + 1) (iy m),
    mv n m (1, 0) (0, 0) (ix m - 1) (iy m), mv n m (1, 0) (1, 0) (ix m) (iy m),
    mv n m (1, 1) (0, 1) (ix m - 1) (iy m), mv n m (1, 1) (1, 1) (ix m) (iy m)]
  · funext r
    simp only [Matrix.kroneckerMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pv, ix, Matrix.one_apply]
    push_cast
    simp
    ring
  all_goals
    intro h
    simp [ix, iy, Finsupp.single_apply]
    try omega

theorem Phi_right (n : ℕ) (m : T2 →₀ ℕ) (hm : ∑ q, m q = n) (i : Fin 3) :
    Phi n (der (1 ⊗ₖ spin 1 i) (monomial m 1)) = (1 ⊗ₖ spin n i) *ᵥ Phi n (monomial m 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hm
  rw [Phi_monomial, kron_right_pv, spin_ev n (iy m) (m (0, 0) + m (1, 0)) (by simp only [iy]; omega), der4]
  rw [sum4, sum4, sum4, sum4, sum4]
  rw [mv n m (0, 0) (0, 0) (ix m) (iy m), mv n m (0, 0) (0, 1) (ix m) (iy m + 1),
    mv n m (0, 1) (0, 1) (ix m) (iy m), mv n m (0, 1) (0, 0) (ix m) (iy m - 1),
    mv n m (1, 0) (1, 1) (ix m) (iy m + 1), mv n m (1, 0) (1, 0) (ix m) (iy m),
    mv n m (1, 1) (1, 0) (ix m) (iy m - 1), mv n m (1, 1) (1, 1) (ix m) (iy m)]
  · funext r
    simp only [Matrix.kroneckerMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pv, iy, Matrix.one_apply]
    push_cast
    simp
    ring
  all_goals
    intro h
    simp [ix, iy, Finsupp.single_apply]
    try omega

theorem der_lin (a b : ℂ) (A B : Matrix T2 T2 ℂ) (p : MvPolynomial T2 ℂ) :
    der (a • A + b • B) p = a • der A p + b • der B p := by
  have : der (a • A + b • B) = a • der A + b • der B := by
    apply derivation_ext; intro q
    simp only [der_X, Derivation.add_apply, Derivation.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, add_mul, Finset.sum_add_distrib, smul_eq_C_mul, Finset.mul_sum, mul_assoc]
  rw [this]; rfl

theorem Phi_der (n : ℕ) (l : Fin 3 × ℂ × ℂ) {p : MvPolynomial T2 ℂ} (hp : p ∈ HD T2 0 n) :
    Phi n (der (lett 1 l) p) = lett n l *ᵥ Phi n p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, rfl⟩ := hp
    have hm : ∑ q, m.1 q = n := by simpa using m.2
    simp only [lett]
    rw [der_lin, map_add, map_smul, map_smul, Phi_left n _ hm, Phi_right n _ hm, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, Matrix.mulVec_add]
  | smul c p _ hp => rw [Derivation.map_smul, map_smul, hp, map_smul, Matrix.mulVec_smul]

theorem Phi_wop (n : ℕ) (w : List (Fin 3 × ℂ × ℂ)) {p : MvPolynomial T2 ℂ} (hp : p ∈ HD T2 0 n) :
    Phi n (wop (w.map (lett 1)) p) = (w.map (lett n)).prod *ᵥ Phi n p := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, wop_cons, Phi_der n l (wop_HD _ hp), ih, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

/-- The quadric. -/
noncomputable def QQ : MvPolynomial T2 ℂ := X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)

theorem spin_half_trace (i : Fin 3) : spin 1 i 1 1 = -spin 1 i 0 0 := by
  fin_cases i <;> simp [spin, Matrix.diagonal]; norm_num

theorem der_QQ (l : Fin 3 × ℂ × ℂ) : der (lett 1 l) QQ = 0 := by
  have h := spin_half_trace l.1
  rw [lett, der_lin]
  have h1 : der (spin 1 l.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) QQ = 0 := by
    simp only [QQ, map_sub, Derivation.leibniz, der_X, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, smul_eq_mul, Matrix.one_apply]
    simp; rw [h, C_neg]; ring
  have h2 : der ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spin 1 l.1) QQ = 0 := by
    simp only [QQ, map_sub, Derivation.leibniz, der_X, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, smul_eq_mul, Matrix.one_apply]
    simp; rw [h, C_neg]; ring
  exact (congrArg₂ (fun a b => l.2.1 • a + l.2.2 • b) h1 h2).trans (by simp)

theorem QQ_mul_monomial (m : T2 →₀ ℕ) : QQ * monomial m 1 =
    monomial (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + m) 1
      - monomial (Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 1 + m) (1 : ℂ) := by
  simp [QQ, X, sub_mul, monomial_mul_monomial]

theorem Phi_QQ (n : ℕ) (p : MvPolynomial T2 ℂ) : Phi n (QQ * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have : monomial m c = c • monomial m (1 : ℂ) := by simp [smul_monomial]
    rw [this, mul_smul_comm, map_smul, QQ_mul_monomial, map_sub, Phi_monomial, Phi_monomial]
    have h1 : ix (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + m)
        = ix (Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 1 + m) := by simp [ix, Finsupp.single_apply]; omega
    have h2 : iy (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + m)
        = iy (Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 1 + m) := by simp [iy, Finsupp.single_apply]; omega
    rw [h1, h2, sub_self, smul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

theorem QQ_HD (n : ℕ) {p : MvPolynomial T2 ℂ} (hp : p ∈ HD T2 2 n) : QQ * p ∈ HD T2 0 n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, rfl⟩ := hp
    have hm := m.2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hm
    simp only [QQ_mul_monomial]
    refine sub_mem (monomial_HD ⟨_, ?_⟩) (monomial_HD ⟨_, ?_⟩) <;>
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, Finsupp.single_apply]; omega
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp

theorem QQ_ne : QQ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun q : T2 => if q.1 = q.2 then (1 : ℂ) else 0) h
  simp [QQ] at this

end XYGIN
