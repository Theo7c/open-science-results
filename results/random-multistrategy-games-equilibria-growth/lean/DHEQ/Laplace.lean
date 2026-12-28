import Mathlib

/-! Laplace's method for `ψ(θ) = p₀ + ∑ p_j e^{iθ_j}` on the cube `(-π, π]^N` (Step 5, analysis).
This replaces the local limit theorem of the paper by one use of dominated convergence. -/

open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

namespace DHEQ

variable {N : ℕ} (p : Fin N → ℝ) (p0 : ℝ)

noncomputable def ee (t : ℝ) : ℂ := exp (I * t)
noncomputable def psi (θ : Fin N → ℝ) : ℂ := p0 + ∑ j, (p j : ℂ) * ee (θ j)
noncomputable def DD (θ : Fin N → ℝ) : ℝ :=
  2 * p0 * ∑ j, p j * (1 - Real.cos (θ j)) + ∑ j, ∑ l, p j * p l * (1 - Real.cos (θ j - θ l))
noncomputable def qq (s : Fin N → ℝ) : ℝ :=
  p0 * ∑ j, p j * s j ^ 2 + (1 / 2) * ∑ j, ∑ l, p j * p l * (s j - s l) ^ 2
noncomputable def LL (i : Fin N) (s : Fin N → ℝ) : ℝ := p i * (s i - ∑ l, p l * s l)

/-- The two kinds of factors, before the limit (`m = n + 1`). -/
noncomputable def HH (n : ℕ) : Option (Fin N) → (Fin N → ℝ) → ℂ
  | none, θ => psi p p0 θ
  | some i, θ => (√((n : ℝ) + 1) : ℝ) * (p i * (ee (θ i) - psi p p0 θ))
/-- ... and in the limit. -/
noncomputable def hh : Option (Fin N) → (Fin N → ℝ) → ℂ
  | none, _ => 1
  | some i, s => I * LL p i s

variable {p p0}

theorem ee_norm (t : ℝ) : ‖ee t‖ = 1 := by rw [ee, mul_comm]; exact norm_exp_ofReal_mul_I t
theorem ee_sub_one (t : ℝ) : ‖ee t - 1‖ ≤ |t| := Real.norm_exp_I_mul_ofReal_sub_one_le
theorem ee_cont : Continuous ee := by unfold ee; fun_prop
theorem psi_cont : Continuous (psi p p0) := by
  have := ee_cont; unfold psi; fun_prop

theorem ee_eq (t : ℝ) : ee t = Real.cos t + Real.sin t * I := by
  rw [ee, mul_comm, exp_mul_I]; simp

theorem psi_sq (h1 : p0 + ∑ j, p j = 1) (θ : Fin N → ℝ) :
    ‖psi p p0 θ‖ ^ 2 = 1 - DD p p0 θ := by
  have e : psi p p0 θ = ((p0 + ∑ j, p j * Real.cos (θ j) : ℝ) : ℂ) +
      ((∑ j, p j * Real.sin (θ j) : ℝ) : ℂ) * I := by
    simp only [psi, ee_eq]
    push_cast
    rw [Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hn : ∀ x y : ℝ, ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  rw [e, hn]
  have h2 : ∑ j, ∑ l, p j * p l * (1 - Real.cos (θ j - θ l)) =
      (∑ j, p j) ^ 2 - (∑ j, p j * Real.cos (θ j)) ^ 2 - (∑ j, p j * Real.sin (θ j)) ^ 2 := by
    simp only [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Real.cos_sub]; ring
  have h3 : ∑ j, p j * (1 - Real.cos (θ j)) = ∑ j, p j - ∑ j, p j * Real.cos (θ j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [DD, h2, h3]
  have : ∑ j, p j = 1 - p0 := by linarith
  rw [this]; ring

theorem qq_eq (h1 : p0 + ∑ j, p j = 1) (s : Fin N → ℝ) :
    qq p p0 s = ∑ j, p j * s j ^ 2 - (∑ j, p j * s j) ^ 2 := by
  have h2 : ∑ j, ∑ l, p j * p l * (s j - s l) ^ 2 =
      2 * (∑ j, p j) * (∑ j, p j * s j ^ 2) - 2 * (∑ j, p j * s j) ^ 2 := by
    have a1 := Finset.sum_mul_sum Finset.univ Finset.univ (fun j => p j * s j ^ 2) p
    have a2 := Finset.sum_mul_sum Finset.univ Finset.univ p (fun j => p j * s j ^ 2)
    have a3 := Finset.sum_mul_sum Finset.univ Finset.univ (fun j => p j * s j) (fun j => p j * s j)
    have a4 : ∑ j, ∑ l, p j * p l * (s j - s l) ^ 2 =
        ∑ j, ∑ l, (p j * s j ^ 2) * p l + ∑ j, ∑ l, p j * (p l * s l ^ 2) -
          2 * ∑ j, ∑ l, (p j * s j) * (p l * s l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [a4, ← a1, ← a2, ← a3]; ring
  rw [qq, h2]
  have : p0 = 1 - ∑ j, p j := by linarith
  rw [this]; ring

theorem exists_delta (hp : ∀ j, 0 < p j) (h0 : 0 < p0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s, δ * ∑ j, s j ^ 2 ≤ qq p p0 s) ∧
      ∀ θ : Fin N → ℝ, (∀ j, |θ j| ≤ Real.pi) → δ * ∑ j, θ j ^ 2 ≤ DD p p0 θ := by
  have hpi := Real.pi_pos
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ ≤ min (p0 * p j) (p0 * p j * (4 / Real.pi ^ 2)) := by
    refine eventually_all.2 fun j => ?_
    have : 0 < min (p0 * p j) (p0 * p j * (4 / Real.pi ^ 2)) := by
      have := hp j; positivity
    exact (eventually_le_nhds this).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ, h3, fun s => ?_, fun θ hθ => ?_⟩
  · have : 0 ≤ ∑ j, ∑ l, p j * p l * (s j - s l) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hp j).le (hp l).le) (sq_nonneg _)
    have h4 : δ * ∑ j, s j ^ 2 ≤ p0 * ∑ j, p j * s j ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((h2 j).trans (min_le_left _ _)) (sq_nonneg _)
    rw [qq]; linarith
  · have : 0 ≤ ∑ j, ∑ l, p j * p l * (1 - Real.cos (θ j - θ l)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hp j).le (hp l).le) (by linarith [Real.cos_le_one (θ j - θ l)])
    have h4 : δ * ∑ j, θ j ^ 2 ≤ 2 * p0 * ∑ j, p j * (1 - Real.cos (θ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h6 : 2 / Real.pi ^ 2 * θ j ^ 2 ≤ 1 - Real.cos (θ j) := by
        linarith [Real.cos_le_one_sub_mul_cos_sq (hθ j)]
      have h7 := mul_le_mul_of_nonneg_right ((h2 j).trans (min_le_right _ _)) (sq_nonneg (θ j))
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_pos h0 (hp j)).le
      calc _ ≤ _ := h7
        _ = 2 * (p0 * p j * (2 / Real.pi ^ 2 * θ j ^ 2)) := by ring
        _ ≤ 2 * (p0 * p j * (1 - Real.cos (θ j))) := by linarith
        _ = _ := by ring
    rw [DD]; linarith

/-- Scaled difference quotients. -/
theorem scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {f' : F}
    (h : HasDerivAt f f' 0) (u : ℝ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) • (f ((√((n : ℝ) + 1))⁻¹ * u) - f 0)) atTop
      (𝓝 (u • f')) := by
  have h1 : HasDerivAt (fun t : ℝ => f (t * u)) (u • f') 0 := by
    have : HasDerivAt (fun t : ℝ => t * u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
    exact HasDerivAt.scomp (0 : ℝ) (by simpa using h) this
  have h2 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    · have : 0 < √((n : ℝ) + 1) := by positivity
      exact (inv_pos.2 this).ne'
  refine (h1.tendsto_slope_zero.comp h2).congr fun n => ?_
  simp

theorem ee_deriv : HasDerivAt ee I 0 := by
  have : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul I
  have h := this.cexp
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul] at h
  exact h

/-- The scaled point `s / √m`. -/
noncomputable def sc (n : ℕ) (s : Fin N → ℝ) : Fin N → ℝ := (√((n : ℝ) + 1))⁻¹ • s

theorem lim_cos (u : ℝ) : Tendsto (fun n : ℕ =>
    ((n : ℝ) + 1) * (1 - Real.cos ((√((n : ℝ) + 1))⁻¹ * u))) atTop (𝓝 (u ^ 2 / 2)) := by
  have h := scaled (Real.hasDerivAt_sin 0) (u / 2)
  have h2 := (h.pow 2).const_mul 2
  simp only [Real.cos_zero, smul_eq_mul, mul_one, Real.sin_zero, sub_zero] at h2
  rw [show u ^ 2 / 2 = 2 * (u / 2) ^ 2 by ring]
  refine h2.congr fun n => ?_
  have e : (√((n : ℝ) + 1))⁻¹ * u = 2 * ((√((n : ℝ) + 1))⁻¹ * (u / 2)) := by ring
  rw [e, Real.cos_two_mul, mul_pow, Real.sq_sqrt (by positivity)]
  have := Real.sin_sq_add_cos_sq ((√((n : ℝ) + 1))⁻¹ * (u / 2))
  linear_combination (2 * ((n : ℝ) + 1)) * this

theorem lim_DD (s : Fin N → ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * DD p p0 (sc n s)) atTop
    (𝓝 (qq p p0 s)) := by
  have h1 : Tendsto (fun n : ℕ => 2 * p0 * ∑ j, p j * (((n : ℝ) + 1) * (1 - Real.cos (sc n s j))) +
      ∑ j, ∑ l, p j * p l * (((n : ℝ) + 1) * (1 - Real.cos (sc n s j - sc n s l)))) atTop
      (𝓝 (2 * p0 * ∑ j, p j * (s j ^ 2 / 2) + ∑ j, ∑ l, p j * p l * ((s j - s l) ^ 2 / 2))) := by
    refine Tendsto.add (Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ =>
      (lim_cos (s j)).const_mul _)) (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
        Tendsto.const_mul _ ?_)
    refine (lim_cos (s j - s l)).congr fun n => ?_
    simp only [sc, Pi.smul_apply, smul_eq_mul, mul_sub]
  have e : 2 * p0 * ∑ j, p j * (s j ^ 2 / 2) + ∑ j, ∑ l, p j * p l * ((s j - s l) ^ 2 / 2) =
      qq p p0 s := by
    simp only [qq, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [← e]
  refine h1.congr fun n => ?_
  simp only [DD, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem lim_pow (h1 : p0 + ∑ j, p j = 1) (s : Fin N → ℝ) :
    Tendsto (fun n : ℕ => (‖psi p p0 (sc n s)‖ ^ 2) ^ n) atTop (𝓝 (Real.exp (-qq p p0 s))) := by
  have h2 := lim_DD (p := p) (p0 := p0) s
  have h3 : Tendsto (fun n : ℕ => DD p p0 (sc n s)) atTop (𝓝 0) := by
    have := h2.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) * -DD p p0 (sc n s)) atTop (𝓝 (-qq p p0 s)) := by
    have := (h2.sub h3).neg
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  refine (Real.tendsto_one_add_pow_exp_of_tendsto h4).congr fun n => ?_
  rw [psi_sq h1]; ring

theorem lim_psi (h1 : p0 + ∑ j, p j = 1) (s : Fin N → ℝ) :
    Tendsto (fun n : ℕ => (√((n : ℝ) + 1) : ℂ) * (psi p p0 (sc n s) - 1)) atTop
      (𝓝 (I * (∑ l, p l * s l : ℝ))) := by
  have h2 : Tendsto (fun n : ℕ => ∑ l, (p l : ℂ) *
      (√((n : ℝ) + 1) • (ee ((√((n : ℝ) + 1))⁻¹ * s l) - ee 0))) atTop
      (𝓝 (∑ l, (p l : ℂ) * (s l • I))) :=
    tendsto_finsetSum _ fun l _ => (scaled ee_deriv (s l)).const_mul _
  have e : I * ((∑ l, p l * s l : ℝ) : ℂ) = ∑ l, (p l : ℂ) * (s l • I) := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [real_smul]; ring
  rw [e]
  refine h2.congr fun n => ?_
  have e0 : ee 0 = 1 := by simp [ee]
  have e1 : (p0 : ℂ) = 1 - ∑ l, (p l : ℂ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h1
  have e2 : psi p p0 (sc n s) - 1 = ∑ l, (p l : ℂ) * (ee (sc n s l) - 1) := by
    rw [psi, e1]; simp only [mul_sub, Finset.sum_sub_distrib, mul_one]; ring
  rw [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e0, real_smul]; simp only [sc, Pi.smul_apply, smul_eq_mul]; ring

theorem lim_HH (h1 : p0 + ∑ j, p j = 1) (o : Option (Fin N)) (s : Fin N → ℝ) :
    Tendsto (fun n : ℕ => HH p p0 n o (sc n s)) atTop (𝓝 (hh p o s)) := by
  have h2 := lim_psi h1 s
  cases o with
  | none =>
    have h3 : Tendsto (fun n : ℕ => ((√((n : ℝ) + 1))⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have h4 := (((continuous_ofReal.tendsto 0).comp h3).mul h2).add_const 1
    simp only [ofReal_zero, zero_mul, zero_add] at h4
    refine h4.congr fun n => ?_
    have : ((√((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < √((n : ℝ) + 1) := by positivity
      exact_mod_cast this.ne'
    simp only [HH, Function.comp, ofReal_inv]
    field_simp
    ring
  | some i =>
    have h3 := scaled ee_deriv (s i)
    have h4 := (h3.sub h2).const_mul (p i : ℂ)
    have e : (p i : ℂ) * (s i • I - I * ((∑ l, p l * s l : ℝ) : ℂ)) = hh p (some i) s := by
      simp only [hh, LL, real_smul]; push_cast; ring
    rw [e] at h4
    refine h4.congr fun n => ?_
    have e0 : ee 0 = 1 := by simp [ee]
    simp only [HH, sc, real_smul, e0, Pi.smul_apply, smul_eq_mul]
    ring

theorem psi_sub_one (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1) (θ : Fin N → ℝ) :
    ‖psi p p0 θ - 1‖ ≤ ‖θ‖ := by
  have e1 : (p0 : ℂ) = 1 - ∑ l, (p l : ℂ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h1
  have e2 : psi p p0 θ - 1 = ∑ l, (p l : ℂ) * (ee (θ l) - 1) := by
    rw [psi, e1]; simp only [mul_sub, Finset.sum_sub_distrib, mul_one]; ring
  rw [e2]
  calc _ ≤ ∑ l, p l * ‖θ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hp l).le]
        exact mul_le_mul_of_nonneg_left ((ee_sub_one _).trans (norm_le_pi_norm θ l)) (hp l).le
    _ = (1 - p0) * ‖θ‖ := by rw [← Finset.sum_mul]; congr 1; linarith
    _ ≤ _ := by nlinarith [norm_nonneg θ]

theorem HH_bound (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1) (n : ℕ)
    (o : Option (Fin N)) (s : Fin N → ℝ) : ‖HH p p0 n o (sc n s)‖ ≤ 1 + 2 * ‖s‖ := by
  have hsn : 0 ≤ ‖s‖ := norm_nonneg _
  cases o with
  | none =>
    simp only [HH, psi]
    refine (norm_add_le _ _).trans ?_
    have : ‖∑ j, (p j : ℂ) * ee (sc n s j)‖ ≤ ∑ j, p j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, ee_norm, mul_one, norm_real, Real.norm_of_nonneg (hp j).le])
    rw [norm_real, Real.norm_of_nonneg h0.le]; linarith
  | some i =>
    have hr : 0 < √((n : ℝ) + 1) := by positivity
    have h2 : ‖ee (sc n s i) - psi p p0 (sc n s)‖ ≤ 2 * ‖sc n s‖ := by
      have : ee (sc n s i) - psi p p0 (sc n s) =
        (ee (sc n s i) - 1) - (psi p p0 (sc n s) - 1) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have := (ee_sub_one (sc n s i)).trans (norm_le_pi_norm (sc n s) i)
      linarith [psi_sub_one hp h0 h1 (sc n s)]
    have hpi : p i ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
      linarith
    have h3 : ‖sc n s‖ = (√((n : ℝ) + 1))⁻¹ * ‖s‖ := by
      rw [sc, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp only [HH, norm_mul, norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (hp i).le]
    calc _ ≤ √((n : ℝ) + 1) * (1 * (2 * ‖sc n s‖)) := by
          gcongr
      _ = 2 * ‖s‖ := by rw [h3]; field_simp
      _ ≤ _ := by linarith

theorem hh_bound (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1)
    (o : Option (Fin N)) (s : Fin N → ℝ) : ‖hh p o s‖ ≤ 1 + 2 * ‖s‖ :=
  le_of_tendsto (lim_HH h1 o s).norm (Eventually.of_forall fun n => HH_bound hp h0 h1 n o s)

theorem bound_int {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun s : Fin N → ℝ => (1 + 2 * ‖s‖) ^ 2 * Real.exp (-(δ * ∑ j, s j ^ 2)) := by
  have h1 : Integrable fun s : Fin N → ℝ => ∏ j, Real.exp (-(δ / 2) * s j ^ 2) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (-(δ / 2) * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by positivity)
  refine (h1.const_mul (2 + 16 / δ)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_sum, ← Finset.mul_sum]
  set T := ∑ j, s j ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : ‖s‖ ^ 2 ≤ T := by
    have : ‖s‖ ≤ √T := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => s j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    calc _ ≤ √T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = T := Real.sq_sqrt hT0
  have h3 : (1 + 2 * ‖s‖) ^ 2 ≤ 2 + 8 * T := by nlinarith [sq_nonneg (1 - 2 * ‖s‖)]
  have h4 : δ / 2 * T + 1 ≤ Real.exp (δ / 2 * T) := Real.add_one_le_exp _
  have h5 : 2 + 8 * T ≤ (2 + 16 / δ) * Real.exp (δ / 2 * T) := by
    have : (2 + 16 / δ) * (δ / 2 * T + 1) = 2 + 8 * T + δ * T + 16 / δ := by field_simp; ring
    have h6 : 0 ≤ δ * T + 16 / δ := by positivity
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 + 16 / δ by positivity)
    linarith
  calc _ ≤ (2 + 16 / δ) * Real.exp (δ / 2 * T) * Real.exp (-(δ * T)) :=
        mul_le_mul_of_nonneg_right (h3.trans h5) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The cube `(-π, π]^N`. -/
def cube (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi

theorem cube_meas : MeasurableSet (cube N) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The integrand on the cube. -/
noncomputable def JJ (p : Fin N → ℝ) (p0 : ℝ) (n : ℕ) (o o' : Option (Fin N)) (θ : Fin N → ℝ) : ℂ :=
  ((‖psi p p0 θ‖ ^ 2) ^ n : ℝ) * (HH p p0 n o θ * conj (HH p p0 n o' θ))

theorem HH_cont (n : ℕ) (o : Option (Fin N)) : Continuous (HH p p0 n o) := by
  have h1 := ee_cont
  have h2 := psi_cont (p := p) (p0 := p0)
  cases o with
  | none => exact h2
  | some i => unfold HH; fun_prop

theorem JJ_cont (n : ℕ) (o o' : Option (Fin N)) : Continuous (JJ p p0 n o o') := by
  have h1 := HH_cont (p := p) (p0 := p0) n o
  have h2 := HH_cont (p := p) (p0 := p0) n o'
  have h3 := psi_cont (p := p) (p0 := p0)
  unfold JJ; fun_prop

/-- **Laplace's method.** -/
theorem laplace (hp : ∀ j, 0 < p j) (h0 : 0 < p0) (h1 : p0 + ∑ j, p j = 1)
    (o o' : Option (Fin N)) :
    Tendsto (fun n : ℕ => ∫ s, (cube N).indicator (JJ p p0 n o o') (sc n s)) atTop
      (𝓝 (∫ s, (Real.exp (-qq p p0 s) : ℂ) * (hh p o s * conj (hh p o' s)))) := by
  obtain ⟨δ, hδ, -, hD⟩ := exists_delta hp h0
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_)
    (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun s => ?_⟩)
    (bound_int (N := N) (half_pos hδ)) (ae_of_all _ fun s => ?_)
  · refine (((JJ_cont n o o').measurable.indicator cube_meas).comp ?_).aestronglyMeasurable
    unfold sc; fun_prop
  · by_cases hs : sc n s ∈ cube N
    · rw [Set.indicator_of_mem hs, JJ, norm_mul, norm_mul, RCLike.norm_conj, norm_real,
        Real.norm_of_nonneg (by positivity), mul_comm]
      have hs' : ∀ j, |sc n s j| ≤ Real.pi := fun j => by
        have := hs j trivial; exact abs_le.2 ⟨this.1.le, this.2⟩
      have h2 : ‖psi p p0 (sc n s)‖ ^ 2 ≤ Real.exp (-(δ * ∑ j, sc n s j ^ 2)) := by
        rw [psi_sq h1]
        have := Real.add_one_le_exp (-(δ * ∑ j, sc n s j ^ 2))
        linarith [hD _ hs']
      have h3 : (‖psi p p0 (sc n s)‖ ^ 2) ^ n ≤ Real.exp (-(δ / 2 * ∑ j, s j ^ 2)) := by
        refine (pow_le_pow_left₀ (by positivity) h2 n).trans ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have e : ∑ j, sc n s j ^ 2 = ((n : ℝ) + 1)⁻¹ * ∑ j, s j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [sc, Pi.smul_apply, smul_eq_mul]
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
        rw [e]
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hT0 : 0 ≤ ∑ j, s j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
        have h4 : (1 : ℝ) / 2 ≤ n * ((n : ℝ) + 1)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hδ.le hT0)
        nlinarith
      have h4 := HH_bound hp h0 h1 n o s
      have h5 := HH_bound hp h0 h1 n o' s
      rw [sq (1 + 2 * ‖s‖)]
      gcongr
    · rw [Set.indicator_of_notMem hs, norm_zero]; positivity
  · have hin : ∀ᶠ n : ℕ in atTop, sc n s ∈ cube N := by
      have h3 : Tendsto (fun n : ℕ => ((√((n : ℝ) + 1))⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      have h4 : ∀ j, ∀ᶠ n : ℕ in atTop, sc n s j ∈ Set.Ioc (-Real.pi) Real.pi := fun j => by
        have h5 := h3.mul_const (s j)
        rw [zero_mul] at h5
        exact h5.eventually (Ioc_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
      filter_upwards [eventually_all.2 h4] with n hn j _ using hn j
    have h2 : Tendsto (fun n : ℕ => JJ p p0 n o o' (sc n s)) atTop
        (𝓝 ((Real.exp (-qq p p0 s) : ℂ) * (hh p o s * conj (hh p o' s)))) :=
      ((continuous_ofReal.tendsto _).comp (lim_pow h1 s)).mul
        ((lim_HH h1 o s).mul ((continuous_conj.tendsto _).comp (lim_HH h1 o' s)))
    refine h2.congr' ?_
    filter_upwards [hin] with n hn
    rw [Set.indicator_of_mem hn]

end DHEQ
