module

import ComplexGeometry.Surface.Ruled.FiberCoordinates
import ComplexGeometry.Manifold.Quotient.QuotientModels
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.Ruled.FiberPencil

/-!
# The product over a base admitting three disjoint sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {σ τ ρ : B → M}
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hsσ : LeftInverse p σ)
  (hτ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ τ) (hsτ : LeftInverse p τ)
  (hρ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ ρ) (hsρ : LeftInverse p ρ)
variable [T2Space M] [PreconnectedSpace M]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
  (h₀ : ∀ b, σ b ≠ τ b) (h₁ : ∀ b, σ b ≠ ρ b) (h₂ : ∀ b, τ b ≠ ρ b)

include hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂

/-- A proper submersion with parametrized rational fibers and three
disjoint holomorphic sections is a holomorphic product over its base. -/
theorem exists_rational_product_of_three_sections (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) M (B × RiemannSphere) ∞,
      (∀ x, (d x).1 = p x) ∧
      (∀ b, d (σ b) = (b,↑(0 : ℂ))) ∧ (∀ b, d (τ b) = (b,RiemannSphere.infinity)) := by
  obtain ⟨q,hq,hz,hi,hc⟩ := exists_fiberPencil_of_three_sections hp hσ hsσ hτ hsτ
    hρ hsρ hpr hd hf h₀ h₁ h₂ e
  have hb := bijective_of_rational_fiber_coordinates hf hc
  have hl := isLocalDiffeomorph_of_rational_fiber_coordinates hp hf hc e hd hq
  let a := Equiv.ofBijective _ hb
  have hg : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ,E) ∞ a.symm := by
    apply contMDiff_of_surjective_chart hl hb.2
    rw [show (a.symm ∘ fun x ↦ (p x,q x)) = id from funext a.symm_apply_apply]
    exact contMDiff_id
  exact ⟨⟨a,hl.contMDiff,hg⟩,fun _ ↦ rfl,
    fun b ↦ Prod.ext (hsσ b) (hz b),fun b ↦ Prod.ext (hsτ b) (hi b)⟩

end ComplexGeometry
