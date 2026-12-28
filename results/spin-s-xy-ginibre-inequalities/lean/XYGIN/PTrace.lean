import Mathlib
import XYGIN.Poly

/-! Traces of words of derivations on the homogeneous polynomials of a given degree. -/

namespace XYGIN

open MvPolynomial
open scoped ComplexOrder

set_option linter.unusedSectionVars false

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Monomials of degree `n - k` (none if `n < k`). -/
abbrev D (σ : Type) [Fintype σ] (k n : ℕ) := {m : σ →₀ ℕ // ∑ q, m q + k = n}

instance (k n : ℕ) : Finite (D σ k n) := by
  have : Function.Injective (fun m : D σ k n => fun q => (⟨m.1 q, by
      have h1 := m.2
      have h2 := Finset.single_le_sum (f := fun q => m.1 q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega⟩ : Fin (n + 1))) := by
    intro m m' h
    apply Subtype.ext; ext q
    exact congrArg Fin.val (congrFun h q)
  exact Finite.of_injective _ this

noncomputable instance (k n : ℕ) : Fintype (D σ k n) := Fintype.ofFinite _

/-- Vectors as polynomials. -/
noncomputable def io (σ : Type) [Fintype σ] [DecidableEq σ] (k n : ℕ) : (D σ k n → ℂ) →ₗ[ℂ] MvPolynomial σ ℂ :=
  Fintype.linearCombination ℂ (fun m : D σ k n => monomial m.1 (1 : ℂ))

/-- Coefficients of a polynomial. -/
noncomputable def pr (σ : Type) [Fintype σ] [DecidableEq σ] (k n : ℕ) : MvPolynomial σ ℂ →ₗ[ℂ] (D σ k n → ℂ) where
  toFun p := fun m => p.coeff m.1
  map_add' p q := by funext m; simp
  map_smul' c p := by funext m; simp

theorem pr_apply {k n : ℕ} (p : MvPolynomial σ ℂ) (m : D σ k n) : pr σ k n p m = p.coeff m.1 := rfl

theorem io_apply {k n : ℕ} (v : D σ k n → ℂ) : io σ k n v = ∑ m, v m • monomial m.1 (1 : ℂ) :=
  Fintype.linearCombination_apply _ _ _

theorem io_single {k n : ℕ} (m : D σ k n) : io σ k n (Pi.single m 1) = monomial m.1 1 := by
  rw [io, Fintype.linearCombination_apply_single, one_smul]

/-- Homogeneous polynomials, as a submodule. -/
noncomputable def HD (σ : Type) [Fintype σ] (k n : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  Submodule.span ℂ (Set.range fun m : D σ k n => monomial m.1 (1 : ℂ))

theorem monomial_HD {k n : ℕ} (m : D σ k n) : monomial m.1 (1 : ℂ) ∈ HD σ k n :=
  Submodule.subset_span ⟨m, rfl⟩

theorem io_mem {k n : ℕ} (v : D σ k n → ℂ) : io σ k n v ∈ HD σ k n := by
  rw [io_apply]; exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (monomial_HD m)

theorem pr_io {k n : ℕ} (v : D σ k n → ℂ) : pr σ k n (io σ k n v) = v := by
  have : pr σ k n ∘ₗ io σ k n = LinearMap.id := by
    apply LinearMap.pi_ext'; intro m; ext m'
    simp only [LinearMap.comp_apply, LinearMap.single_apply, io_single, pr_apply, coeff_monomial, LinearMap.id_apply,
      Pi.single_apply, Subtype.ext_iff]
    simp only [eq_comm]
  exact LinearMap.congr_fun this v

theorem io_pr {k n : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ HD σ k n) : io σ k n (pr σ k n p) = p := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨m, rfl⟩ := hp; simp only [← io_single, pr_io]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | smul c p _ hp => rw [map_smul, map_smul, hp]

theorem der_HD (T : Matrix σ σ ℂ) {k n : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ HD σ k n) : der T p ∈ HD σ k n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, rfl⟩ := hp
    simp only [der_monomial]
    refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun p _ => ?_
    by_cases h : m.1 q = 0
    · simp [h]
    · refine Submodule.smul_mem _ _ (monomial_HD ⟨m.1 - Finsupp.single q 1 + Finsupp.single p 1, ?_⟩)
      have h1 := m.2
      have h2 : ∑ x, (m.1 - Finsupp.single q 1 + Finsupp.single p 1 : σ →₀ ℕ) x + 1 = ∑ x, m.1 x + 1 := by
        have e : m.1 = (m.1 - Finsupp.single q 1) + Finsupp.single q 1 := by
          ext x
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hx
          · subst hx; omega
          · simp
        conv_rhs => rw [e]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      omega
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hp

theorem wop_HD (w : List (Matrix σ σ ℂ)) {k n : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ HD σ k n) :
    wop w p ∈ HD σ k n := by
  induction w with
  | nil => exact hp
  | cons T w ih => exact der_HD T ih

theorem mem_HD_of_homog {k n e : ℕ} (he : e + k = n) {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous e) :
    p ∈ HD σ k n := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have : monomial m (p.coeff m) = p.coeff m • monomial m (1 : ℂ) := by simp [smul_monomial]
  rw [this]
  refine Submodule.smul_mem _ _ (monomial_HD ⟨m, ?_⟩)
  have h := hp (mem_support_iff.1 hm)
  rw [← he, ← h]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]

theorem lsub_HD (W : Matrix σ τ ℂ) {k n : ℕ} {p : MvPolynomial τ ℂ} (hp : p ∈ HD τ k n) :
    lsub W p ∈ HD σ k n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, rfl⟩ := hp
    refine mem_HD_of_homog (e := 1 * ∑ q, m.1 q) (by rw [one_mul]; exact m.2) ?_
    refine MvPolynomial.IsHomogeneous.aeval (isHomogeneous_monomial _ ?_) _ fun k => ?_
    · simp [Finsupp.degree_eq_sum]
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp

/-- A linear map of polynomials, cut down to one degree. -/
noncomputable def cut (k n : ℕ) (f : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) : (D τ k n → ℂ) →ₗ[ℂ] (D σ k n → ℂ) :=
  pr σ k n ∘ₗ f ∘ₗ io τ k n

theorem io_cut {k n : ℕ} {f : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial σ ℂ}
    (hf : ∀ p ∈ HD τ k n, f p ∈ HD σ k n) (v) : io σ k n (cut k n f v) = f (io τ k n v) :=
  io_pr (hf _ (io_mem v))

/-- Trace of a word on one degree. -/
noncomputable def ptr (k n : ℕ) (w : List (Matrix σ σ ℂ)) : ℂ := LinearMap.trace ℂ _ (cut k n (wop w))

theorem ptr_eq (k n : ℕ) (w : List (Matrix σ σ ℂ)) :
    ptr k n w = ∑ m : D σ k n, (wop w (monomial m.1 1)).coeff m.1 := by
  rw [ptr, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), Matrix.trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [cut, LinearMap.comp_apply, io_single, pr_apply]

/-- The trace does not depend on the choice of variables. -/
theorem ptr_change (W : Matrix σ τ ℂ) (W' : Matrix τ σ ℂ) (h : W * W' = 1) (h' : W' * W = 1) (k n : ℕ)
    (w : List (Matrix τ τ ℂ)) : ptr k n (w.map fun T => W * T * W') = ptr k n w := by
  have hw : ∀ p, wop (w.map fun T => W * T * W') (lsub W p) = lsub W (wop w p) := by
    intro p
    induction w with
    | nil => rfl
    | cons T w ih =>
      rw [List.map_cons, wop_cons, ih, wop_cons, lsub_der W T (W * T * W')]
      rw [Matrix.mul_assoc, h', Matrix.mul_one]
  have hc : cut k n (wop (w.map fun T => W * T * W'))
      = cut k n (lsub W).toLinearMap ∘ₗ cut k n (wop w) ∘ₗ cut k n (lsub W').toLinearMap := by
    refine LinearMap.ext fun v => ?_
    apply (show Function.Injective (io σ k n) from fun a b hab => by rw [← pr_io a, hab, pr_io])
    simp only [LinearMap.comp_apply]
    rw [io_cut fun p hp => wop_HD _ hp, io_cut fun p hp => lsub_HD W hp, io_cut fun p hp => wop_HD _ hp,
      io_cut fun p hp => lsub_HD W' hp]
    simp only [AlgHom.toLinearMap_apply]
    rw [← hw, lsub_lsub W W' h]
  have h1 : cut k n (lsub W').toLinearMap ∘ₗ cut k n (lsub W).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    apply (show Function.Injective (io τ k n) from fun a b hab => by rw [← pr_io a, hab, pr_io])
    simp only [LinearMap.comp_apply]
    rw [io_cut fun p hp => lsub_HD W' hp, io_cut fun p hp => lsub_HD W hp]
    simp only [AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [lsub_lsub W' W h']
  rw [ptr, hc, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h1, LinearMap.comp_id, ptr]

/-- "Spectators only help", summed: the trace on degree `n` is at least the trace on degree `n - 2`. -/
theorem ptr_mono {w : List (Matrix σ σ ℂ)} (hw : ∀ T ∈ w, ∀ a b, 0 ≤ T a b) (z : σ) (n : ℕ) :
    ptr 2 n w ≤ ptr 0 n w := by
  classical
  rw [ptr_eq, ptr_eq]
  let u : D σ 2 n → D σ 0 n := fun m => ⟨Finsupp.single z 1 + Finsupp.single z 1 + m.1, by
    have := m.2
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]; omega⟩
  have hu : Function.Injective u := by
    intro m m' h
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hm : ∀ m : σ →₀ ℕ, monomial m (1 : ℂ) ∈ nn σ := fun m => monomial_mem_nn m zero_le_one
  calc _ ≤ ∑ m : D σ 2 n, (wop w (monomial (u m).1 1)).coeff (u m).1 := by
        refine Finset.sum_le_sum fun m _ => ?_
        obtain ⟨r, hr, e⟩ := wop_spectator hw z (hm m.1)
        have e1 : monomial (u m).1 (1 : ℂ) = X z * X z * monomial m.1 1 := by
          simp [u, X, monomial_mul_monomial]
        have e2 : (X z * X z : MvPolynomial σ ℂ) = monomial (Finsupp.single z 1 + Finsupp.single z 1) 1 := by
          simp [X, monomial_mul_monomial]
        rw [e1, e, MvPolynomial.coeff_add, e2]
        have : (monomial (Finsupp.single z 1 + Finsupp.single z 1) (1 : ℂ) * wop w (monomial m.1 1)).coeff (u m).1
            = (wop w (monomial m.1 1)).coeff m.1 := by
          simp only [u]; rw [coeff_monomial_mul, one_mul]
        rw [this]
        exact le_add_of_nonneg_right (hr _)
    _ = ∑ m ∈ Finset.univ.map ⟨u, hu⟩, (wop w (monomial m.1 1)).coeff m.1 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun m _ _ => wop_mem_nn hw (hm m.1) m.1

end XYGIN
