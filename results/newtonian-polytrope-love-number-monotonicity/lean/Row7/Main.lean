import Row7.Compare
import Row7.Radau

/-!
# The theorem: `k_l` falls strictly with the polytropic index
-/

namespace Row7

open Set Filter Topology

/-- `U` as a function of the fraction `x = ξ / ξ₁` of the radius. -/
noncomputable def W (n ξ₁ : ℝ) (θ θ' : ℝ → ℝ) (x : ℝ) : ℝ := U n θ θ' (ξ₁ * x)

lemma LaneEmden.profile {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
    (hn0 : 0 ≤ n) (hn5 : n < 5) : Profile (W n ξ₁ θ θ') := by
  have mem : ∀ x ∈ Ioo (0 : ℝ) 1, ξ₁ * x ∈ Ioo 0 ξ₁ := fun x hx =>
    ⟨mul_pos H.pos_radius hx.1, mul_lt_of_lt_one_right H.pos_radius hx.2⟩
  have lin : Tendsto (fun x => ξ₁ * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun x => ξ₁ * x) (𝓝 0) (𝓝 (ξ₁ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_pos_right] with x hx using mul_pos H.pos_radius hx
  refine ⟨fun x hx => ?_, fun x hx => H.U_pos (mem x hx), fun x hx => ?_,
    H.U_tendsto_centre.comp lin⟩
  · exact ((H.U_deriv (mem x hx)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  · rcases hn0.lt_or_eq with h | h
    · exact ((H.U_lt_three h hn5).2 _ (mem x hx)).le
    · subst h
      exact (LaneEmden.U_eq_three H _ (mem x hx)).le

/-- **Main theorem.** For Newtonian polytropes of indices `0 ≤ m < n < 5` and every `l ≥ 2`,
the apsidal constant `k_l` is strictly smaller for `n` than for `m`. -/
theorem apsidal_strictly_falls {n m ξn ξm : ℝ} {θn θn' θm θm' ηn ηm : ℝ → ℝ} {l : ℕ}
    (hm0 : 0 ≤ m) (hmn : m < n) (hn5 : n < 5) (hl : 2 ≤ l)
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm')
    (Rn : Radau l (W n ξn θn θn') ηn) (Rm : Radau l (W m ξm θm θm') ηm) :
    apsidal l ηn < apsidal l ηm :=
  apsidal_lt hl (Hn.profile (hm0.trans hmn.le) hn5) (Hm.profile hm0 (hmn.trans hn5)) Rn Rm
    (U_lt Hn Hm hm0 hmn hn5)

/-- The surface value used in `apsidal` is a genuine limit, lying in `[l-2, l+1]`. -/
theorem surface_value {n ξ₁ : ℝ} {θ θ' η : ℝ → ℝ} {l : ℕ} (hn0 : 0 ≤ n) (hn5 : n < 5)
    (hl : 2 ≤ l) (H : LaneEmden n ξ₁ θ θ') (R : Radau l (W n ξ₁ θ θ') η) :
    Tendsto η (𝓝[<] 1) (𝓝 (surf η)) ∧ surf η ∈ Icc ((l : ℝ) - 2) (l + 1) :=
  ⟨R.tendsto_surf (H.profile hn0 hn5) hl, R.surf_mem (H.profile hn0 hn5) hl⟩

/-- The same statement for a whole family: `n ↦ k_l(n)` is strictly decreasing on `[0, 5)`. -/
theorem apsidal_strictAntiOn {l : ℕ} (hl : 2 ≤ l) (ξ₁ : ℝ → ℝ) (θ θ' η : ℝ → ℝ → ℝ)
    (H : ∀ n ∈ Ico (0 : ℝ) 5, LaneEmden n (ξ₁ n) (θ n) (θ' n))
    (R : ∀ n ∈ Ico (0 : ℝ) 5, Radau l (W n (ξ₁ n) (θ n) (θ' n)) (η n)) :
    StrictAntiOn (fun n => apsidal l (η n)) (Ico 0 5) := fun m hm n hn hmn =>
  apsidal_strictly_falls hm.1 hmn hn.2 hl (H n hn) (H m hm) (R n hn) (R m hm)

end Row7
