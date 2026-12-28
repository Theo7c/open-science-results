import DHEQ.CubeBd
import DHEQ.LimCov

/-! Step 6: the limit of the integrals, by splitting `ℝ^N` into unit cubes. -/

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace DHEQ

/-- Convergence of integrals from pointwise convergence and a uniform `L²` bound. -/
theorem ui_lim {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (h2 : ∀ n, ∫⁻ x, f n x ^ 2 ∂μ ≤ 1) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
  have low : ∫⁻ x, g x ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := by
    calc _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ :=
          lintegral_congr fun x => (hl x).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le hf
  have up : ∀ L : ℕ, limsup (fun n => ∫⁻ x, f n x ∂μ) atTop ≤
      ∫⁻ x, g x ∂μ + ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun L => by
    set l : ℝ≥0∞ := ((L + 1 : ℕ) : ℝ≥0∞) with hl'
    have l0 : l ≠ 0 := by rw [hl']; exact_mod_cast L.succ_ne_zero
    have lt : l ≠ ⊤ := ENNReal.natCast_ne_top _
    have pt : ∀ a : ℝ≥0∞, a ≤ min a l + l⁻¹ * a ^ 2 := fun a => by
      rcases le_total a l with h | h
      · rw [min_eq_left h]; exact le_self_add
      · refine le_trans ?_ le_add_self
        calc a = l⁻¹ * l * a := by rw [ENNReal.inv_mul_cancel l0 lt, one_mul]
          _ ≤ l⁻¹ * a * a := by gcongr
          _ = _ := by rw [sq, mul_assoc]
    have h1 : ∀ n, ∫⁻ x, f n x ∂μ ≤ ∫⁻ x, min (f n x) l ∂μ + l⁻¹ := fun n => by
      calc _ ≤ ∫⁻ x, (min (f n x) l + l⁻¹ * f n x ^ 2) ∂μ := lintegral_mono fun x => pt _
        _ = ∫⁻ x, min (f n x) l ∂μ + l⁻¹ * ∫⁻ x, f n x ^ 2 ∂μ := by
          rw [lintegral_add_left ((hf n).min measurable_const),
            lintegral_const_mul _ ((hf n).pow_const 2)]
        _ ≤ _ := by gcongr; exact (mul_le_mul_right (h2 n) _).trans (by rw [mul_one])
    have h3 : Tendsto (fun n => ∫⁻ x, min (f n x) l ∂μ + l⁻¹) atTop
        (𝓝 (∫⁻ x, min (g x) l ∂μ + l⁻¹)) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      refine tendsto_lintegral_of_dominated_convergence (fun _ => l)
        (fun n => (hf n).min measurable_const) (fun n => ae_of_all _ fun x => min_le_right _ _) ?_
        (ae_of_all _ fun x => (hl x).min tendsto_const_nhds)
      rw [lintegral_const]; exact ENNReal.mul_ne_top lt (measure_ne_top _ _)
    calc _ ≤ limsup (fun n => ∫⁻ x, min (f n x) l ∂μ + l⁻¹) atTop :=
          limsup_le_limsup (Eventually.of_forall h1)
      _ = _ := h3.limsup_eq
      _ ≤ _ := by gcongr; exact min_le_left _ _
  have up' : limsup (fun n => ∫⁻ x, f n x ∂μ) atTop ≤ ∫⁻ x, g x ∂μ := by
    have h := (tendsto_const_nhds (x := ∫⁻ x, g x ∂μ)).add
      ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero)
    rw [add_zero] at h
    exact ge_of_tendsto' h up
  exact tendsto_of_le_liminf_of_limsup_le low up'

variable {N : ℕ}

theorem mem_Qc {c : Fin N → ℤ} {z : Fin N → ℝ} : z ∈ Qc c ↔ c = fun i => ⌊z i⌋ := by
  simp only [Qc, Set.mem_univ_pi, Set.mem_Ico, funext_iff]
  exact forall_congr' fun i => by rw [eq_comm, Int.floor_eq_iff]

theorem cubes {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) (f : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ z in A, f z = ∑' c, ∫⁻ z in A ∩ Qc c, f z := by
  have h : A = ⋃ c, A ∩ Qc c := by
    ext z; simp [mem_Qc]
  conv_lhs => rw [h]
  refine lintegral_iUnion (fun c => hA.inter (Qc_meas c)) (fun c c' hc => ?_) f
  refine Set.disjoint_left.2 fun z hz hz' => hc ?_
  rw [mem_Qc.1 hz.2, mem_Qc.1 hz'.2]

/-- `h_m`, `m = n + 1`. -/
noncomputable def hm (n : ℕ) (z : Fin N → ℝ) : ℝ := √(Cv (n + 1) z).det / √((n : ℝ) + 1) ^ N

theorem hm_cont (n : ℕ) : Continuous (hm (N := N) n) :=
  ((Cv_cont (n + 1)).matrix_det.sqrt).div_const _
theorem hm_nonneg (n : ℕ) (z : Fin N → ℝ) : 0 ≤ hm n z := by unfold hm; positivity

theorem sqrt_pow' {a : ℝ} (ha : 0 ≤ a) (N : ℕ) : √(a ^ N) = √a ^ N := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt ha]

theorem hm_mul (n : ℕ) (z : Fin N → ℝ) : √(Cv (n + 1) z).det = √((n : ℝ) + 1) ^ N * hm n z := by
  have : 0 < √((n : ℝ) + 1) := by positivity
  rw [hm]; field_simp

theorem hm_cube (n : ℕ) (c : Fin N → ℤ) : ∫⁻ z in Qc c, ENNReal.ofReal (hm n z) ≤
    ENNReal.ofReal (Cn N) * ∫⁻ z in Qc c, ENNReal.ofReal √(DD' z) := by
  have h := cube_sqrt (N := N) (Nat.succ_pos n) c
  have hs : 0 < √((n : ℝ) + 1) ^ N := by positivity
  simp only [Nat.succ_eq_add_one, hm_mul, Nat.cast_add, Nat.cast_one,
    sqrt_pow' (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)] at h
  simp_rw [ENNReal.ofReal_mul hs.le] at h
  rw [lintegral_const_mul _ (hm_cont n).measurable.ennreal_ofReal,
    ENNReal.ofReal_mul (Cn_nonneg N), mul_comm (ENNReal.ofReal (Cn N)), mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 h

theorem hm_sq (n : ℕ) (c : Fin N → ℤ) : ∫⁻ z in Qc c, ENNReal.ofReal (hm n z) ^ 2 ≤ 1 := by
  have h := cube_sq (N := N) (Nat.succ_pos n) c
  have hs : (0 : ℝ) < ((n : ℝ) + 1) ^ N := by positivity
  have e : ∀ z : Fin N → ℝ, ENNReal.ofReal (Cv (n + 1) z).det =
      ENNReal.ofReal (((n : ℝ) + 1) ^ N) * ENNReal.ofReal (hm n z) ^ 2 := fun z => by
    rw [← ENNReal.ofReal_pow (hm_nonneg n z), ← ENNReal.ofReal_mul hs.le]
    congr 1
    have h1 := Real.sq_sqrt (Cv_det_pos (Nat.succ_pos n) z).le
    rw [Nat.succ_eq_add_one, hm_mul, mul_pow, ← pow_mul, mul_comm N 2, pow_mul,
      Real.sq_sqrt (by positivity)] at h1
    exact h1.symm
  simp only [Nat.succ_eq_add_one, e, Nat.cast_add, Nat.cast_one] at h
  rw [lintegral_const_mul _ ((hm_cont n).measurable.ennreal_ofReal.pow_const 2)] at h
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (((n : ℝ) + 1) ^ N))
    (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [mul_one]; exact h

theorem hm_bd (n : ℕ) : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (hm n z) ≤
    ENNReal.ofReal (Cn N) * ∫⁻ z : Fin N → ℝ, ENNReal.ofReal √(DD' z) := by
  rw [← setLIntegral_univ, ← setLIntegral_univ (fun z : Fin N → ℝ => ENNReal.ofReal √(DD' z)),
    cubes MeasurableSet.univ, cubes MeasurableSet.univ, ← ENNReal.tsum_mul_left]
  simp only [Set.univ_inter]
  exact ENNReal.tsum_le_tsum fun c => hm_cube n c

theorem hm_int_lim (hfin : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal √(DD' z) ≠ ⊤)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    Tendsto (fun n => ∫⁻ z in A, ENNReal.ofReal (hm n z)) atTop
      (𝓝 (∫⁻ z in A, ENNReal.ofReal (√(DD' z) / √2 ^ N))) := by
  simp_rw [cubes hA, ← lintegral_count]
  refine tendsto_lintegral_of_dominated_convergence
    (fun c => ENNReal.ofReal (Cn N) * ∫⁻ z in Qc c, ENNReal.ofReal √(DD' z))
    (fun n => measurable_of_countable _)
    (fun n => ae_of_all _ fun c => (lintegral_mono_set Set.inter_subset_right).trans (hm_cube n c))
    ?_ (ae_of_all _ fun c => ?_)
  · rw [lintegral_count, ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have := cubes (N := N) MeasurableSet.univ fun z => ENNReal.ofReal √(DD' z)
    simp only [Set.univ_inter, setLIntegral_univ] at this
    rwa [← this]
  · haveI : IsFiniteMeasure (volume.restrict (A ∩ Qc c)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.inter_subset_right).trans_lt (by rw [Qc_vol]; exact ENNReal.one_lt_top)⟩
    refine ui_lim (fun n => (hm_cont n).measurable.ennreal_ofReal)
      (fun z => (ENNReal.continuous_ofReal.tendsto _).comp (hm_lim z)) fun n => ?_
    exact (lintegral_mono_set Set.inter_subset_right).trans (hm_sq n c)

end DHEQ
