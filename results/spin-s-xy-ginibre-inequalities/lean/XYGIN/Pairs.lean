import Mathlib
import XYGIN.Cone
import XYGIN.Rep

/-! Ginibre's doubling identity: products of one-site spin operators stay in the cone after doubling. -/

namespace XYGIN

open Matrix Kronecker
open scoped ComplexOrder

section Abstract

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {d : Λ → Type} [∀ x, Fintype (d x)] [∀ x, DecidableEq (d x)]

/-- `A₊` and `e A₋` are in the cone. -/
def Pr (G : ∀ x, Set (Matrix (d x × d x) (d x × d x) ℂ)) (e : ℂ) (A : Matrix (∀ x, d x) (∀ x, d x) ℂ) : Prop :=
  dL A + dR A ∈ cone G ∧ e • (dL A - dR A) ∈ cone G

variable {G : ∀ x, Set (Matrix (d x × d x) (d x × d x) ℂ)} {e : ℂ}

theorem Pr_mul (he : e * e = 1) {A B : Matrix (∀ x, d x) (∀ x, d x) ℂ} (hA : Pr G e A) (hB : Pr G e B) :
    Pr G e (A * B) := by
  have h2 : (0 : ℂ) ≤ 1 / 2 := by positivity
  constructor
  · have : dL (A * B) + dR (A * B) = (1 / 2 : ℂ) • ((dL A + dR A) * (dL B + dR B)
        + (e • (dL A - dR A)) * (e • (dL B - dR B))) := by
      rw [smul_mul_smul_comm, he, one_smul, map_mul, map_mul]
      simp only [add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [this]; exact smul_mem_cone h2 (add_mem (mul_mem hA.1 hB.1) (mul_mem hA.2 hB.2))
  · have : e • (dL (A * B) - dR (A * B)) = (1 / 2 : ℂ) • ((dL A + dR A) * (e • (dL B - dR B))
        + (e • (dL A - dR A)) * (dL B + dR B)) := by
      rw [mul_smul_comm, smul_mul_assoc, map_mul, map_mul]
      simp only [add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [this]; exact smul_mem_cone h2 (add_mem (mul_mem hA.1 hB.2) (mul_mem hA.2 hB.1))

theorem Pr_one : Pr G e (1 : Matrix (∀ x, d x) (∀ x, d x) ℂ) := by
  constructor
  · rw [map_one, map_one]; exact add_mem (one_mem _) (one_mem _)
  · rw [map_one, map_one, sub_self, smul_zero]; exact zero_mem _

theorem Pr_pow (he : e * e = 1) {A : Matrix (∀ x, d x) (∀ x, d x) ℂ} (hA : Pr G e A) (k : ℕ) : Pr G e (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Pr_one
  | succ k ih => rw [pow_succ]; exact Pr_mul he ih hA

theorem Pr_site {x : Λ} {M : Matrix (d x) (d x) ℂ} (h1 : M ⊗ₖ 1 + 1 ⊗ₖ M ∈ G x) (h2 : e • (M ⊗ₖ 1 - 1 ⊗ₖ M) ∈ G x) :
    Pr G e (site x M) := by
  constructor
  · rw [dL_site, dR_site, ← site_add]; exact site_mem h1
  · rw [dL_site, dR_site, ← site_sub, ← site_smul]; exact site_mem h2

end Abstract

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : Λ → ℕ)

/-- The one-site letters. -/
def LG (i j : Fin 3) (x : Λ) : Set (Matrix (Fin (n x + 1) × Fin (n x + 1)) (Fin (n x + 1) × Fin (n x + 1)) ℂ) :=
  {A | ∃ l ∈ ({(i, 1, 1), (i, 1, -1), (j, 1, 1), (j, -1, 1)} : Set (Fin 3 × ℂ × ℂ)), A = lett (n x) l}

theorem LG_mem {i j : Fin 3} {x : Λ} {l : Fin 3 × ℂ × ℂ}
    (hl : l ∈ ({(i, 1, 1), (i, 1, -1), (j, 1, 1), (j, -1, 1)} : Set (Fin 3 × ℂ × ℂ)))
    {A : Matrix (Fin (n x + 1) × Fin (n x + 1)) (Fin (n x + 1) × Fin (n x + 1)) ℂ} (h : A = lett (n x) l) :
    A ∈ LG n i j x := by
  rw [LG, Set.mem_setOf_eq]; exact ⟨l, hl, h⟩

theorem Pr_i (i j : Fin 3) (m : Λ → ℕ) : Pr (LG n i j) 1 (prodOp n i m) := by
  change Pr _ 1 (tens fun x => spin (n x) i ^ m x)
  refine tens_induction _ Pr_one (fun A B hA hB => Pr_mul (by norm_num) hA hB) fun x => ?_
  rw [← site_pow]
  refine Pr_pow (by norm_num) (Pr_site ?_ ?_) _
  · exact LG_mem n (l := (i, 1, 1)) (by simp) (by simp [lett])
  · exact LG_mem n (l := (i, 1, -1)) (by simp) (by simp [lett, sub_eq_add_neg])

theorem Pr_j (i j : Fin 3) (m : Λ → ℕ) : Pr (LG n i j) (-1) (prodOp n j m) := by
  change Pr _ (-1) (tens fun x => spin (n x) j ^ m x)
  refine tens_induction _ Pr_one (fun A B hA hB => Pr_mul (by norm_num) hA hB) fun x => ?_
  rw [← site_pow]
  refine Pr_pow (by norm_num) (Pr_site ?_ ?_) _
  · exact LG_mem n (l := (j, 1, 1)) (by simp) (by simp [lett])
  · exact LG_mem n (l := (j, -1, 1)) (by simp) (by simp [lett, sub_eq_add_neg, add_comm])

/-- The doubled exponent, with possibly different couplings on the two copies. -/
theorem exponent_mem (i j : Fin 3) (F : Finset (Λ → ℕ)) (Ji Jj Ji' Jj' : (Λ → ℕ) → ℝ) (h1 : ∀ m, 0 ≤ Ji m)
    (h2 : ∀ m, 0 ≤ Jj' m) (h3 : ∀ m, Ji m ≤ Ji' m) (h4 : ∀ m, Jj' m ≤ Jj m) (t : ℝ) (ht : 0 ≤ t) :
    dL ((-t : ℂ) • ham n i j F Ji' Jj') + dR ((-t : ℂ) • ham n i j F Ji Jj) ∈ cone (LG n i j) := by
  have e : dL ((-t : ℂ) • ham n i j F Ji' Jj') + dR ((-t : ℂ) • ham n i j F Ji Jj) =
      ∑ m ∈ F, ((((t * (Ji' m + Ji m) / 2 : ℝ) : ℂ) • (dL (prodOp n i m) + dR (prodOp n i m))
        + ((t * (Ji' m - Ji m) / 2 : ℝ) : ℂ) • ((1 : ℂ) • (dL (prodOp n i m) - dR (prodOp n i m))))
        + (((t * (Jj' m + Jj m) / 2 : ℝ) : ℂ) • (dL (prodOp n j m) + dR (prodOp n j m))
        + ((t * (Jj m - Jj' m) / 2 : ℝ) : ℂ) • ((-1 : ℂ) • (dL (prodOp n j m) - dR (prodOp n j m))))) := by
    have q : ∀ Ki Kj : (Λ → ℕ) → ℝ, (-t : ℂ) • ham n i j F Ki Kj =
        ∑ m ∈ F, (t : ℂ) • ((Ki m : ℂ) • prodOp n i m + (Kj m : ℂ) • prodOp n j m) := by
      intro Ki Kj; rw [ham, smul_neg, neg_smul, neg_neg, Finset.smul_sum]
    rw [q, q, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_smul, map_add]
    push_cast
    module
  have nn : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ ((t * r / 2 : ℝ) : ℂ) := fun r hr =>
    Complex.zero_le_real.2 (by positivity)
  rw [e]
  refine Subsemiring.sum_mem _ fun m _ => add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact smul_mem_cone (nn _ (by linarith [h1 m, h3 m])) (Pr_i n i j m).1
  · exact smul_mem_cone (nn _ (by linarith [h3 m])) (Pr_i n i j m).2
  · exact smul_mem_cone (nn _ (by linarith [h2 m, h4 m])) (Pr_j n i j m).1
  · exact smul_mem_cone (nn _ (by linarith [h4 m])) (Pr_j n i j m).2

theorem dbl_expH_mem (i j : Fin 3) (F : Finset (Λ → ℕ)) (Ji Jj Ji' Jj' : (Λ → ℕ) → ℝ) (h1 : ∀ m, 0 ≤ Ji m)
    (h2 : ∀ m, 0 ≤ Jj' m) (h3 : ∀ m, Ji m ≤ Ji' m) (h4 : ∀ m, Jj' m ≤ Jj m) (t : ℝ) (ht : 0 ≤ t) :
    dbl (expH n (ham n i j F Ji' Jj') t) (expH n (ham n i j F Ji Jj) t) ∈ ccone (LG n i j) := by
  rw [expH, expH, dbl_exp]
  exact exp_mem_ccone (exponent_mem n i j F Ji Jj Ji' Jj' h1 h2 h3 h4 t ht)

end XYGIN
