import Mathlib

/-! The trace is additive along a short exact sequence `0 → U → E → V → 0` of finite-dimensional spaces. -/

namespace XYGIN

theorem trace_exact {E V U : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (f : E →ₗ[ℂ] E) (g : V →ₗ[ℂ] V) (h : U →ₗ[ℂ] U) (Φ : E →ₗ[ℂ] V) (Q : U →ₗ[ℂ] E)
    (hΦ : LinearMap.range Φ = ⊤) (hQ : LinearMap.ker Q = ⊥) (hex : LinearMap.ker Φ = LinearMap.range Q)
    (h1 : Φ ∘ₗ f = g ∘ₗ Φ) (h2 : f ∘ₗ Q = Q ∘ₗ h) :
    LinearMap.trace ℂ E f = LinearMap.trace ℂ V g + LinearMap.trace ℂ U h := by
  obtain ⟨σ, hσ⟩ := Φ.exists_rightInverse_of_surjective hΦ
  obtain ⟨ψ, hψ⟩ := Q.exists_leftInverse_of_injective hQ
  have hσ' : ∀ v, Φ (σ v) = v := fun v => LinearMap.congr_fun hσ v
  have hψ' : ∀ u, ψ (Q u) = u := fun u => LinearMap.congr_fun hψ u
  have hΦQ : ∀ u, Φ (Q u) = 0 := fun u => by
    have : Q u ∈ LinearMap.ker Φ := by rw [hex]; exact ⟨u, rfl⟩
    exact this
  let χ : E →ₗ[ℂ] U := ψ ∘ₗ (LinearMap.id - σ ∘ₗ Φ)
  have hsplit : ∀ x, x = σ (Φ x) + Q (χ x) := by
    intro x
    have : x - σ (Φ x) ∈ LinearMap.range Q := by
      rw [← hex]; simp [hσ']
    obtain ⟨u, hu⟩ := this
    have hc : χ x = u := by
      change ψ (x - σ (Φ x)) = u
      rw [← hu, hψ']
    rw [hc, hu]; abel
  have hχQ : χ ∘ₗ Q = LinearMap.id := by
    ext u
    change ψ (Q u - σ (Φ (Q u))) = u
    rw [hΦQ, map_zero, sub_zero, hψ']
  have hf : f = (f ∘ₗ σ) ∘ₗ Φ + (f ∘ₗ Q) ∘ₗ χ := by
    ext x
    conv_lhs => rw [hsplit x, map_add]
    rfl
  have e1 : LinearMap.trace ℂ E ((f ∘ₗ σ) ∘ₗ Φ) = LinearMap.trace ℂ V g := by
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, hσ, LinearMap.comp_id]
  have e2 : LinearMap.trace ℂ E ((f ∘ₗ Q) ∘ₗ χ) = LinearMap.trace ℂ U h := by
    rw [LinearMap.trace_comp_comm', h2, ← LinearMap.comp_assoc, hχQ, LinearMap.id_comp]
  rw [hf, map_add, e1, e2]

end XYGIN
