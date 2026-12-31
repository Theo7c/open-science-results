import Row7.Complete

/-!
# The hypotheses are satisfiable: `n = 0` and `n = 1`
-/

namespace Row7

open Set Filter Topology Real

/-- The uniform sphere, `θ = 1 - ξ²/6`, `ξ₁ = √6`. -/
theorem laneEmden_zero : LaneEmden 0 (√6) (fun ξ => 1 - ξ ^ 2 / 6) (fun ξ => -(ξ / 3)) where
  pos_radius := by positivity
  cont := by fun_prop
  deriv ξ _ := (((hasDerivAt_pow 2 ξ).div_const 6).const_sub 1).congr_deriv (by push_cast; ring)
  ode ξ h := by
    refine (((hasDerivAt_id ξ).div_const 3).fun_neg).congr_deriv ?_
    have : ξ ≠ 0 := h.1.ne'
    rw [Real.rpow_zero]
    field_simp
    ring
  init := by norm_num
  init' := by
    have h := (tendsto_pow_right (k := 1) one_ne_zero).div_const 3 |>.neg
    simpa using h
  pos ξ h := by
    have s : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have : ξ ^ 2 < √6 ^ 2 := pow_lt_pow_left₀ h.2 h.1 two_ne_zero
    linarith
  zero := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- `n = 1`, `θ = sin ξ / ξ`, `ξ₁ = π`. -/
theorem laneEmden_one :
    LaneEmden 1 π Real.sinc (fun ξ => (ξ * cos ξ - sin ξ) / ξ ^ 2) where
  pos_radius := pi_pos
  cont := continuous_sinc.continuousOn
  deriv ξ h := by
    have h0 : ξ ≠ 0 := h.1.ne'
    have d := (Real.hasDerivAt_sin ξ).fun_div (hasDerivAt_id ξ) h0
    have e : Real.sinc =ᶠ[𝓝 ξ] fun x => sin x / id x := by
      filter_upwards [isOpen_ne.mem_nhds h0] with x hx using sinc_of_ne_zero hx
    refine (d.congr_of_eventuallyEq e).congr_deriv ?_
    simp only [id]
    ring
  ode ξ h := by
    have h0 : ξ ≠ 0 := h.1.ne'
    have d := (((hasDerivAt_id ξ).fun_mul (Real.hasDerivAt_cos ξ)).fun_sub
      (Real.hasDerivAt_sin ξ)).fun_div (hasDerivAt_pow 2 ξ) (pow_ne_zero 2 h0)
    refine d.congr_deriv ?_
    rw [Real.rpow_one, sinc_of_ne_zero h0]
    simp only [id]
    push_cast
    field_simp
    ring
  init := sinc_zero
  init' := by
    have gd : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x => x * cos x - sin x) (-(x * sin x)) x := fun x _ =>
      (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x)).fun_sub
        (Real.hasDerivAt_sin x)).congr_deriv (by simp only [id]; ring)
    have g0 : Tendsto (fun x => x * cos x - sin x) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun x : ℝ => x * cos x - sin x := by fun_prop
      have := h.tendsto 0
      simp only [zero_mul, sin_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have go : (fun x : ℝ => -(x * sin x)) =o[𝓝[>] 0] fun x => x ^ 1 := by
      have s : (fun x : ℝ => sin x) =o[𝓝[>] 0] fun _ => (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have := Real.continuous_sin.tendsto 0
        rw [sin_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (((Asymptotics.isBigO_refl (fun x : ℝ => x) (𝓝[>] 0)).mul_isLittleO s).neg_left).congr_right
        (fun x => by ring)
    exact (isLittleO_of_deriv one_pos gd g0 go).tendsto_div_nhds_zero
  pos ξ h := by
    rcases h.1.lt_or_eq with h' | h'
    · rw [sinc_of_ne_zero h'.ne']
      exact div_pos (sin_pos_of_pos_of_lt_pi h' h.2) h'
    · rw [← h', sinc_zero]
      exact one_pos
  zero := by rw [sinc_of_ne_zero pi_ne_zero, sin_pi, zero_div]

/-- A closed instance: every `k_l` with `l ≥ 2` is strictly smaller at `n = 1` than at `n = 0`. -/
theorem one_below_zero {l : ℕ} (hl : 2 ≤ l) :
    ∃ η₁ η₀, Radau l (W 1 π Real.sinc (fun ξ => (ξ * cos ξ - sin ξ) / ξ ^ 2)) η₁ ∧
      Radau l (W 0 (√6) (fun ξ => 1 - ξ ^ 2 / 6) (fun ξ => -(ξ / 3))) η₀ ∧
      apsidal l η₁ < apsidal l η₀ :=
  apsidal_strictly_falls' le_rfl one_pos (by norm_num) hl laneEmden_one laneEmden_zero

/-- For the uniform sphere the regular solution is `η = l - 2`, giving `k_l = 3 / (4 (l - 1))`. -/
theorem radau_uniform {l : ℕ} :
    Radau l (fun _ => 3) (fun _ => (l : ℝ) - 2) ∧
      (2 ≤ l → apsidal l (fun _ => (l : ℝ) - 2) = 3 / (4 * ((l : ℝ) - 1))) := by
  refine ⟨⟨fun x _ => (hasDerivAt_const x _).congr_deriv ?_, tendsto_const_nhds⟩, fun hl => ?_⟩
  · rw [show (l : ℝ) * (l + 1) - (l - 2) * (l - 2 - 1) - 2 * 3 * (l - 2 + 1) = 0 by ring, zero_div]
  · have e : surf (fun _ => (l : ℝ) - 2) = l - 2 := tendsto_const_nhds.limUnder_eq
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have h1 : (l : ℝ) - 1 ≠ 0 := by intro h; linarith
    have h2 : (l : ℝ) + (l - 2) ≠ 0 := by intro h; linarith
    unfold apsidal
    rw [e]
    field_simp
    ring

end Row7
