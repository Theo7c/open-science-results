import Row7.Existence

/-!
# The theorem with only the Lane–Emden solutions assumed
-/

namespace Row7

open Set Filter Topology

/-- `3 - U = O(x²)` on the whole interval. -/
lemma LaneEmden.rate {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
    (hn0 : 0 ≤ n) (hn5 : n < 5) :
    ∃ C, ∀ x ∈ Ioo (0 : ℝ) 1, 3 - W n ξ₁ θ θ' x ≤ C * x ^ 2 := by
  have P := H.profile hn0 hn5
  -- near the centre
  have lim : Tendsto (fun ξ => (3 - U n θ θ' ξ) / ξ ^ 2) (𝓝[>] 0) (𝓝 (n / 5)) := by
    have o : (fun ξ => U n θ θ' ξ - (3 - n * ξ ^ 2 / 5)) =o[𝓝[>] 0] fun ξ => ξ ^ 2 := by
      have h1 := H.expU.trans (isLittleO_pow_right (k := 2) (m := 4) (by norm_num))
      have h2 : (fun x : ℝ => x ^ 4 * (n * (19 * n - 25) / 1050)) =o[𝓝[>] 0] fun x => x ^ 2 :=
        ((isLittleO_pow_right (k := 2) (m := 4) (by norm_num)).mul_isBigO
          (Asymptotics.isBigO_const_const _ (one_ne_zero' ℝ) _)).congr_right (fun x => mul_one _)
      exact (h1.add h2).congr_left (fun x => by ring)
    have := o.tendsto_div_nhds_zero.const_sub (n / 5)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_pos_right] with x hx
    have : x ≠ 0 := hx.ne'
    field_simp
    ring
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (lim.eventually_lt_const (show n / 5 < 1 by linarith))
  have hδ0 : (0 : ℝ) < δ := hδ
  have h1 := H.pos_radius
  refine ⟨max (ξ₁ ^ 2) (3 * ξ₁ ^ 2 / δ ^ 2), fun x hx => ?_⟩
  have mem : ξ₁ * x ∈ Ioo 0 ξ₁ := ⟨mul_pos h1 hx.1, mul_lt_of_lt_one_right h1 hx.2⟩
  have x2 : 0 ≤ x ^ 2 := sq_nonneg x
  by_cases h : ξ₁ * x < δ
  · have : (3 - U n θ θ' (ξ₁ * x)) / (ξ₁ * x) ^ 2 < 1 := hsub ⟨mem.1, h⟩
    rw [div_lt_one (pow_pos mem.1 2), mul_pow] at this
    exact this.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) x2)
  · have big : δ ^ 2 ≤ (ξ₁ * x) ^ 2 := pow_le_pow_left₀ hδ0.le (not_lt.1 h) 2
    have e : (3 : ℝ) ≤ 3 * ξ₁ ^ 2 / δ ^ 2 * x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ0 2)]
      rw [mul_pow] at big
      linarith
    have := P.pos x hx
    have := mul_le_mul_of_nonneg_right (le_max_right (ξ₁ ^ 2) (3 * ξ₁ ^ 2 / δ ^ 2)) x2
    linarith

/-- The regular solution of Radau's equation exists for every such background. -/
theorem LaneEmden.radau_exists {n ξ₁ : ℝ} {θ θ' : ℝ → ℝ} (H : LaneEmden n ξ₁ θ θ')
    (hn0 : 0 ≤ n) (hn5 : n < 5) {l : ℕ} (hl : 2 ≤ l) : ∃ η, Radau l (W n ξ₁ θ θ') η := by
  obtain ⟨C, hC⟩ := H.rate hn0 hn5
  exact Row7.radau_exists hl (H.profile hn0 hn5) hC

/-- The theorem with the existence of both Radau solutions included in the conclusion. -/
theorem apsidal_strictly_falls' {n m ξn ξm : ℝ} {θn θn' θm θm' : ℝ → ℝ} {l : ℕ}
    (hm0 : 0 ≤ m) (hmn : m < n) (hn5 : n < 5) (hl : 2 ≤ l)
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm') :
    ∃ ηn ηm, Radau l (W n ξn θn θn') ηn ∧ Radau l (W m ξm θm θm') ηm ∧
      apsidal l ηn < apsidal l ηm := by
  obtain ⟨ηn, Rn⟩ := Hn.radau_exists (hm0.trans hmn.le) hn5 hl
  obtain ⟨ηm, Rm⟩ := Hm.radau_exists hm0 (hmn.trans hn5) hl
  exact ⟨ηn, ηm, Rn, Rm, apsidal_strictly_falls hm0 hmn hn5 hl Hn Hm Rn Rm⟩

end Row7
