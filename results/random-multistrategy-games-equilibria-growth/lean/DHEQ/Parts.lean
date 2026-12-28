import DHEQ.Freq
import DHEQ.Limit

/-! Parts 1 to 4, for any count given by the integral formula. -/

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace DHEQ

variable {N : ℕ}

theorem kap_pos' (N : ℕ) : 0 < kap N := kap_pos N

theorem rpow_half {a : ℝ} (ha : 0 ≤ a) (N : ℕ) : a ^ ((N : ℝ) / 2) = √a ^ N := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring

theorem two_sub (n : ℕ) : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring

theorem scale_eq (N n : ℕ) : scale N (n + 2) = √((n : ℝ) + 1) ^ N / √2 ^ N := by
  rw [scale, two_sub, rpow_half (by positivity), Real.sqrt_div (by positivity), div_pow]

theorem scale_pos (N n : ℕ) : 0 < scale N (n + 2) := by rw [scale_eq]; positivity

theorem dz_eq (n : ℕ) (z : Fin N → ℝ) :
    dz N (n + 2) z = ENNReal.ofReal (kap N / 2 ^ N * √((n : ℝ) + 1) ^ N) * ENNReal.ofReal (hm n z) := by
  have := kap_pos N
  rw [dz, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change kap N / 2 ^ N * √(Cv (n + 1) z).det = _
  rw [hm_mul]; ring

theorem dz_int (n : ℕ) (B : Set (Fin N → ℝ)) : ∫⁻ z in B, dz N (n + 2) z =
    ENNReal.ofReal (kap N / 2 ^ N * √((n : ℝ) + 1) ^ N) * ∫⁻ z in B, ENNReal.ofReal (hm n z) := by
  simp_rw [dz_eq]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The normalised integrals converge. -/
theorem dz_lim {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) :
    Tendsto (fun d => (∫⁻ z in B, dz N d z) / ENNReal.ofReal (scale N d)) atTop
      (𝓝 (∫⁻ z in B, ENNReal.ofReal (kap N / 2 ^ N * √(DD' z)))) := by
  have hk := kap_pos N
  rw [← tendsto_add_atTop_iff_nat 2]
  have hfin : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal √(DD' z) ≠ ⊤ := by
    rw [int_DD']; exact ENNReal.ofReal_ne_top
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (kap N / 2 ^ N * √2 ^ N))
    (hm_int_lim hfin hB) (Or.inr ENNReal.ofReal_ne_top)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have e : ∀ z : Fin N → ℝ, ENNReal.ofReal (kap N / 2 ^ N * √2 ^ N) *
      ENNReal.ofReal (√(DD' z) / √2 ^ N) = ENNReal.ofReal (kap N / 2 ^ N * √(DD' z)) := fun z => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (0 : ℝ) < √2 ^ N := by positivity
    field_simp
  simp_rw [e] at h
  refine h.congr fun n => ?_
  have hs := scale_pos N n
  rw [dz_int, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hs, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
  congr 2
  rw [scale_eq]
  have : (0 : ℝ) < √((n : ℝ) + 1) ^ N := by positivity
  field_simp

theorem total : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (kap N / 2 ^ N * √(DD' z)) = 1 := by
  have hk := kap_pos N
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ kap N / 2 ^ N by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, int_DD', ← ENNReal.ofReal_mul (by positivity),
    show kap N / 2 ^ N * (2 ^ N / kap N) = 1 by field_simp, ENNReal.ofReal_one]

/-- A positive sequence with a positive limit is bounded below and above by positive constants. -/
theorem two_sided {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) {L : ℝ} (hL : 0 < L)
    (h : Tendsto u atTop (𝓝 L)) : ∃ c C : ℝ, 0 < c ∧ ∀ n, c ≤ u n ∧ u n ≤ C := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  obtain ⟨M, hM⟩ := (h.inv₀ hL.ne').bddAbove_range
  have h1 : ∀ n, (u n)⁻¹ ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 < M := (inv_pos.2 (hu 0)).trans_le (h1 0)
  exact ⟨M⁻¹, C, inv_pos.2 hM0, fun n => ⟨inv_le_of_inv_le₀ (hu n) (h1 n), hC ⟨n, rfl⟩⟩⟩

variable {cnt : ℕ → Set (Fin N → ℝ) → ℝ≥0∞}

theorem part1 (H : ∀ d A, MeasurableSet A → cnt d A = ∫⁻ z in ex ⁻¹' A, dz N d z) :
    Part1 N cnt := by
  have h := dz_lim (N := N) MeasurableSet.univ
  rw [setLIntegral_univ, total] at h
  refine h.congr fun d => ?_
  rw [H d _ MeasurableSet.univ, Set.preimage_univ]

theorem part2 (H : ∀ d A, MeasurableSet A → cnt d A = ∫⁻ z in ex ⁻¹' A, dz N d z) :
    Part2 N cnt := by
  have hk := kap_pos N
  have hC := Cn_nonneg N
  have hd : ∀ d : ℕ, 2 ≤ d → ∃ n, d = n + 2 := fun d h => ⟨d - 2, by omega⟩
  have hrp : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) ^ ((N : ℝ) / 2) = √((n : ℝ) + 1) ^ N := fun n => by
    rw [two_sub, rpow_half (by positivity)]
  have hE : ∀ d, cnt d Set.univ = ∫⁻ z, dz N d z := fun d => by
    rw [H d _ MeasurableSet.univ, Set.preimage_univ, setLIntegral_univ]
  have up : ∀ n : ℕ, cnt (n + 2) Set.univ ≤ ENNReal.ofReal (Cn N * √((n : ℝ) + 1) ^ N) := fun n => by
    have h1 := dz_int (N := N) n Set.univ
    rw [setLIntegral_univ, setLIntegral_univ] at h1
    rw [hE, h1]
    refine (mul_le_mul_right (hm_bd n) _).trans (le_of_eq ?_)
    rw [int_DD', ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  let e : ℕ → ℝ := fun n => (cnt (n + 2) Set.univ).toReal
  have hfin : ∀ n, cnt (n + 2) Set.univ ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (up n)
  have hpos : ∀ n, 0 < e n := fun n => by
    refine ENNReal.toReal_pos (fun h0 => ?_) (hfin n)
    rw [hE, lintegral_eq_zero_iff (by
      unfold dz; exact (((Cv_cont _).matrix_det.sqrt).const_mul _).measurable.ennreal_ofReal)] at h0
    have h2 : (volume : Measure (Fin N → ℝ)) Set.univ = 0 := by
      refine measure_mono_null (fun z _ => ?_) h0
      have : 0 < dz N (n + 2) z := ENNReal.ofReal_pos.2 (mul_pos (by positivity)
        (Real.sqrt_pos.2 (Cv_det_pos (by omega) z)))
      exact this.ne'
    exact (NeZero.ne _ : (volume : Measure (Fin N → ℝ)) ≠ 0) (Measure.measure_univ_eq_zero.1 h2)
  let u : ℕ → ℝ := fun n => e n / √((n : ℝ) + 1) ^ N
  have hs : ∀ n : ℕ, 0 < √((n : ℝ) + 1) ^ N := fun n => by positivity
  have hu : ∀ n, 0 < u n := fun n => div_pos (hpos n) (hs n)
  have hL : (0 : ℝ) < (√2 ^ N)⁻¹ := by positivity
  have hlim : Tendsto u atTop (𝓝 (√2 ^ N)⁻¹) := by
    have h1 := (tendsto_add_atTop_iff_nat 2).2 (part1 H)
    have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    have h3 := h2.mul_const (√2 ^ N)⁻¹
    rw [ENNReal.toReal_one, one_mul] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp, ENNReal.toReal_div, ENNReal.toReal_ofReal (scale_pos N n).le, u, e]
    rw [scale_eq]
    have := hs n
    field_simp
  obtain ⟨c, _, hc, hcu⟩ := two_sided hu hL hlim
  refine ⟨⟨c, hc, fun d h => ?_⟩, fun d h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := hd d h
    rw [hrp]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    exact (le_div_iff₀ (hs n)).1 (hcu n).1
  · obtain ⟨n, rfl⟩ := hd d h
    rw [hrp]; exact up n
  · rw [← tendsto_add_atTop_iff_nat 2]
    have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h1 := ((hlim.log hL.ne').div_atTop hlog).add_const ((N : ℝ) / 2)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have h2 : (cnt (n + 2) Set.univ).toReal = u n * ((n : ℝ) + 1) ^ ((N : ℝ) / 2) := by
      rw [rpow_half (by positivity)]; exact (div_mul_cancel₀ _ (hs n).ne').symm
    rw [h2, two_sub, Real.log_mul (hu n).ne' (by positivity), Real.log_rpow (by positivity)]
    field_simp

/-- The density of zeros at `t`. -/
noncomputable def Fd (N d : ℕ) (t : Fin N → ℝ) : ℝ :=
  kap N * √(Cv (d - 1) (lg t)).det / ∏ i, t i

theorem Fd_density (H : ∀ d A, MeasurableSet A → cnt d A = ∫⁻ z in ex ⁻¹' A, dz N d z) (d : ℕ) :
    IsDensity N (cnt d) (Fd N d) := by
  have hk := kap_pos N
  have hP : ∀ t ∈ orth N, 0 < ∏ i, t i := fun t ht => Finset.prod_pos fun i _ => ht i
  refine ⟨?_, fun t ht => ?_, fun A hA hAo => ?_⟩
  · refine ContinuousOn.div (continuousOn_const.mul
      (((Cv_cont _).matrix_det.sqrt).comp_continuousOn lg_cont)) (by fun_prop)
      fun t ht => (hP t ht).ne'
  · have := hP t ht; unfold Fd; positivity
  · rw [H d A hA, ex_lint hA hAo]
    refine setLIntegral_congr_fun hA fun t ht => ?_
    have := hP t (hAo ht)
    rw [dz, ← ENNReal.ofReal_mul (by positivity), Fd]
    congr 1; field_simp

theorem IsDensity.unique {c : Set (Fin N → ℝ) → ℝ≥0∞} {f g : (Fin N → ℝ) → ℝ}
    (hf : IsDensity N c f) (hg : IsDensity N c g) : Set.EqOn f g (orth N) := by
  have ho := orth_open (N := N)
  have h1 : (fun t => ENNReal.ofReal (f t)) =ᵐ[volume.restrict (orth N)]
      fun t => ENNReal.ofReal (g t) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (hf.1.aemeasurable ho.measurableSet).ennreal_ofReal
      (hg.1.aemeasurable ho.measurableSet).ennreal_ofReal fun s hs _ => ?_
    rw [Measure.restrict_restrict hs, ← hf.2.2 _ (hs.inter ho.measurableSet) Set.inter_subset_right,
      ← hg.2.2 _ (hs.inter ho.measurableSet) Set.inter_subset_right]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho hf.1 hg.1
  filter_upwards [h1, ae_restrict_mem ho.measurableSet] with t ht hto
  exact (ENNReal.ofReal_eq_ofReal_iff (hf.2.1 t hto) (hg.2.1 t hto)).1 ht

theorem Fd_lim {t : Fin N → ℝ} (ht : t ∈ orth N) :
    Tendsto (fun n : ℕ => Fd N (n + 2) t / √((n : ℝ) + 1) ^ N) atTop
      (𝓝 (limDens N t / √2 ^ N)) := by
  have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have h := (hm_lim (lg t)).const_mul (kap N / ∏ i, t i)
  have e : kap N / (∏ i, t i) * (√(∏ j, xz (lg t) j) / √2 ^ N) = limDens N t / √2 ^ N := by
    have h1 := DD'_lg ht
    rw [limDens, mul_assoc _ ((∏ i, t i) ^ (-(1 / 2) : ℝ)), ← h1]
    change _ = kap N * _ / _
    rw [DD']; ring
  rw [e] at h
  refine h.congr fun n => ?_
  change _ = kap N * √(Cv (n + 1) (lg t)).det / (∏ i, t i) / _
  ring

theorem limDens_pos {t : Fin N → ℝ} (ht : t ∈ orth N) : 0 < limDens N t := by
  have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hS : 0 < 1 + ∑ i, t i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht i).le
    linarith
  have hG : 0 < Real.Gamma (((N : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have := Real.pi_pos
  unfold limDens; positivity

theorem part3 (H : ∀ d A, MeasurableSet A → cnt d A = ∫⁻ z in ex ⁻¹' A, dz N d z) :
    Part3 N cnt := by
  refine ⟨fun d _ => ⟨_, Fd_density H d⟩, fun f hf t ht => ?_⟩
  have hfF : ∀ n : ℕ, f (n + 2) t = Fd N (n + 2) t := fun n =>
    (hf _ (by omega)).unique (Fd_density H _) ht
  have hP : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hs : ∀ n : ℕ, 0 < √((n : ℝ) + 1) ^ N := fun n => by positivity
  have h2 : (0 : ℝ) < √2 ^ N := by positivity
  constructor
  · rw [← tendsto_add_atTop_iff_nat 2]
    have h := (Fd_lim ht).mul_const (√2 ^ N)
    rw [div_mul_cancel₀ _ h2.ne'] at h
    refine h.congr fun n => ?_
    rw [hfF, scale_eq]
    have := hs n
    field_simp
  · have hF : ∀ n : ℕ, 0 < Fd N (n + 2) t / √((n : ℝ) + 1) ^ N := fun n =>
      div_pos (div_pos (mul_pos (kap_pos N) (Real.sqrt_pos.2 (Cv_det_pos (by omega) _))) hP) (hs n)
    obtain ⟨c, C, hc, h⟩ := two_sided hF (div_pos (limDens_pos ht) h2) (Fd_lim ht)
    refine ⟨c, C, hc, fun d hd => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    rw [two_sub, rpow_half (by positivity), hfF]
    exact ⟨(le_div_iff₀ (hs n)).1 (h n).1, (div_le_iff₀ (hs n)).1 (h n).2⟩

theorem part4 {eq : ℕ → Set (Fin (N + 1) → ℝ) → ℝ≥0∞}
    (H : ∀ d A, MeasurableSet A → eq d A = ∫⁻ z in xz ⁻¹' A, dz N d z) : Part4 N eq := by
  intro A hA _
  have h := dz_lim (N := N) (xz_meas hA)
  rw [← dir_eq hA] at h
  exact h.congr fun d => by rw [H d A hA]

end DHEQ
