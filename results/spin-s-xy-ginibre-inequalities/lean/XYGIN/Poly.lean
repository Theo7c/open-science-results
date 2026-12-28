import Mathlib

/-! Linear derivations of a polynomial ring, and Lemma 2 of the written proof: "spectators only help". -/

namespace XYGIN

open MvPolynomial
open scoped ComplexOrder

set_option linter.unusedSectionVars false

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- The derivation with `X q ↦ ∑ p, T p q X p`. -/
noncomputable def der (T : Matrix σ σ ℂ) : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  mkDerivation ℂ fun q => ∑ p, C (T p q) * X p

theorem der_X (T : Matrix σ σ ℂ) (q : σ) : der T (X q) = ∑ p, C (T p q) * X p := by simp [der]

theorem der_add (T T' : Matrix σ σ ℂ) : der (T + T') = der T + der T' := by
  apply derivation_ext; intro q
  simp [der_X, add_mul, Finset.sum_add_distrib]

theorem der_sub (T T' : Matrix σ σ ℂ) : der (T - T') = der T - der T' := by
  apply derivation_ext; intro q
  simp [der_X, sub_mul, Finset.sum_sub_distrib]

theorem der_monomial (T : Matrix σ σ ℂ) (m : σ →₀ ℕ) :
    der T (monomial m 1) =
      ∑ q, ∑ p, ((m q : ℂ) * T p q) • monomial (m - Finsupp.single q 1 + Finsupp.single p 1) (1 : ℂ) := by
  rw [der, mkDerivation_monomial, one_smul, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [X, C_mul_monomial, monomial_mul_monomial, smul_monomial]
  simp

/-- Linear substitution of variables, `X k ↦ ∑ p, W p k X p`. -/
noncomputable def lsub (W : Matrix σ τ ℂ) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun k => ∑ p, C (W p k) * X p

theorem lsub_X (W : Matrix σ τ ℂ) (k : τ) : lsub W (X k) = ∑ p, C (W p k) * X p := by simp [lsub]

/-- A substitution intertwines two derivations as soon as the matrices do. -/
theorem lsub_der (W : Matrix σ τ ℂ) (T : Matrix τ τ ℂ) (T' : Matrix σ σ ℂ) (h : W * T = T' * W)
    (p : MvPolynomial τ ℂ) : lsub W (der T p) = der T' (lsub W p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : der T (C a) = 0 := (der T).map_algebraMap a
    have h2 : der T' (C a) = 0 := (der T').map_algebraMap a
    have h3 : lsub W (C a) = C a := (lsub W).commutes a
    rw [h1, h3, h2, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have hC : ∀ (a : ℂ) (q : MvPolynomial σ ℂ), der T' (C a * q) = C a * der T' q := by
      intro a q; rw [← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul]
    have hC' : ∀ (a : ℂ), lsub W (C a) = C a := fun a => (lsub W).commutes a
    have key : lsub W (der T (X k)) = der T' (lsub W (X k)) := by
      simp only [der_X, lsub_X, map_sum, map_mul, hC, hC', Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := congrFun (congrFun h s) k
      simp only [Matrix.mul_apply] at this
      have h' := congrArg (fun z => C z * (X s : MvPolynomial σ ℂ)) this
      simp only [map_sum, map_mul, Finset.sum_mul] at h'
      calc _ = _ := Finset.sum_congr rfl fun x _ => by ring
        _ = _ := h'
        _ = _ := Finset.sum_congr rfl fun x _ => by ring
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp, key]

theorem lsub_lsub (W : Matrix σ τ ℂ) (W' : Matrix τ σ ℂ) (h : W * W' = 1) (p : MvPolynomial σ ℂ) :
    lsub W (lsub W' p) = p := by
  have : (lsub W).comp (lsub W') = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    have hC' : ∀ (a : ℂ), lsub W (C a) = C a := fun a => (lsub W).commutes a
    simp only [AlgHom.comp_apply, lsub_X, map_sum, map_mul, hC', Finset.mul_sum, AlgHom.id_apply]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ x, C (W' x k) * (C (W s x) * X s) = C ((1 : Matrix σ σ ℂ) s k) * (X s : MvPolynomial σ ℂ) := by
      intro s
      rw [← h, Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring
    simp only [this, Matrix.one_apply]
    rw [Finset.sum_eq_single k] <;> simp +contextual
  exact DFunLike.congr_fun this p

/-- Polynomials with nonnegative coefficients. -/
noncomputable def nn (σ : Type) : Subsemiring (MvPolynomial σ ℂ) where
  carrier := {p | ∀ m, 0 ≤ p.coeff m}
  mul_mem' := by
    classical
    intro a b ha hb m
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ha _) (hb _)
  one_mem' := by
    classical
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' := by
    intro a b ha hb m
    rw [MvPolynomial.coeff_add]; exact add_nonneg (ha _) (hb _)
  zero_mem' := by intro m; simp

theorem monomial_mem_nn (m : σ →₀ ℕ) {c : ℂ} (hc : 0 ≤ c) : monomial m c ∈ nn σ := by
  intro k; rw [MvPolynomial.coeff_monomial]; split_ifs <;> simp [hc]

theorem smul_mem_nn {c : ℂ} (hc : 0 ≤ c) {p : MvPolynomial σ ℂ} (hp : p ∈ nn σ) : c • p ∈ nn σ := by
  intro k; rw [MvPolynomial.coeff_smul]; exact mul_nonneg hc (hp k)

theorem X_mem_nn (a : σ) : X a ∈ nn σ := monomial_mem_nn _ zero_le_one

theorem der_mem_nn {T : Matrix σ σ ℂ} (hT : ∀ a b, 0 ≤ T a b) {p : MvPolynomial σ ℂ} (hp : p ∈ nn σ) :
    der T p ∈ nn σ := by
  rw [p.as_sum, map_sum]
  refine Subsemiring.sum_mem _ fun m _ => ?_
  have : monomial m (p.coeff m) = p.coeff m • monomial m (1 : ℂ) := by simp [smul_monomial]
  rw [this, Derivation.map_smul, der_monomial]
  refine smul_mem_nn (hp m) (Subsemiring.sum_mem _ fun q _ => Subsemiring.sum_mem _ fun p _ => ?_)
  exact smul_mem_nn (mul_nonneg (by exact_mod_cast Nat.zero_le _) (hT _ _)) (monomial_mem_nn _ zero_le_one)

/-- The operator of a word of derivations. -/
noncomputable def wop (w : List (Matrix σ σ ℂ)) : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  w.foldr (fun T L => (der T : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ∘ₗ L) LinearMap.id

@[simp] theorem wop_nil (p : MvPolynomial σ ℂ) : wop [] p = p := rfl
@[simp] theorem wop_cons (T : Matrix σ σ ℂ) (w) (p : MvPolynomial σ ℂ) : wop (T :: w) p = der T (wop w p) := rfl

theorem wop_mem_nn {w : List (Matrix σ σ ℂ)} (hw : ∀ T ∈ w, ∀ a b, 0 ≤ T a b) {p : MvPolynomial σ ℂ}
    (hp : p ∈ nn σ) : wop w p ∈ nn σ := by
  induction w with
  | nil => exact hp
  | cons T w ih =>
    exact der_mem_nn (hw T (by simp)) (ih fun T hT => hw T (by simp [hT]))

/-- Lemma 2: two more quanta in the mode `z` can only increase the coefficients. -/
theorem wop_spectator {w : List (Matrix σ σ ℂ)} (hw : ∀ T ∈ w, ∀ a b, 0 ≤ T a b) (z : σ)
    {p : MvPolynomial σ ℂ} (hp : p ∈ nn σ) :
    ∃ r ∈ nn σ, wop w (X z * X z * p) = X z * X z * wop w p + r := by
  induction w with
  | nil => exact ⟨0, zero_mem _, by simp⟩
  | cons T w ih =>
    have hw' : ∀ T ∈ w, ∀ a b, 0 ≤ T a b := fun T hT => hw T (by simp [hT])
    obtain ⟨r, hr, e⟩ := ih hw'
    have hT := hw T (by simp)
    refine ⟨(X z * der T (X z) + X z * der T (X z)) * wop w p + der T r, ?_, ?_⟩
    · have h1 := X_mem_nn z
      have h2 := der_mem_nn hT h1
      exact add_mem (mul_mem (add_mem (mul_mem h1 h2) (mul_mem h1 h2)) (wop_mem_nn hw' hp)) (der_mem_nn hT hr)
    · rw [wop_cons, e, map_add, wop_cons]
      simp only [Derivation.leibniz, smul_eq_mul]
      ring

/-- A word of derivations killing `Q` commutes with multiplication by `Q`. -/
theorem wop_mul {w : List (Matrix σ σ ℂ)} {Q : MvPolynomial σ ℂ} (hw : ∀ T ∈ w, der T Q = 0)
    (p : MvPolynomial σ ℂ) : wop w (Q * p) = Q * wop w p := by
  induction w with
  | nil => rfl
  | cons T w ih =>
    rw [wop_cons, ih fun T hT => hw T (by simp [hT]), wop_cons, Derivation.leibniz, hw T (by simp)]
    simp

end XYGIN
