module

import ComplexGeometry.Surface.Intersection.Equation.JacobianSubmersion
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.Manifold.Product.SumDifferential
import ComplexGeometry.Surface.Intersection.Equation.RankTwoQuotient
import ComplexGeometry.Surface.Intersection.Equation.TransverseJacobian

/-!
# Coordinates at a ramification point of a two-dimensional map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
variable [IsManifold 𝓘(ℂ,E) ∞ M] (k : Basis (Fin 2) ℂ E)
variable [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ)

include e in
theorem jacobian_parameters_of_centered_length (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hf' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ f y - f x) x)
    (hg' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g y - g x) x)
    (h : FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf',ofFun hg'}) ∧
      finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf',ofFun hg'}) ≤ 2)
    (hz : chartWedge k f g x x = 0) :
    Surjective (modelDifferential E ℂ (chartWedge k f g x) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) ∧
      (modelDifferential E ℂ f x = 0 → Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) := by
  have := h.1
  have he := chartWedge_sub_const k hf hg (f x) (g x)
  have hz' := he.eq_of_nhds.trans hz
  have hd := he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
  have hd' := congrArg ContinuousLinearMap.toLinearMap hd
  have h₁ := surjective_jacobian_of_length_le_two hf' hg' (sub_self _) (sub_self _) h.2 e k hz'
  have h₂ := injective_jacobian_left_of_length_le_two hf' hg' (sub_self _) (sub_self _) h.2 e k hz'
  have h₃ := injective_jacobian_of_length_le_two hf' hg' (sub_self _) (sub_self _) h.2 e k hz'
  have h₄ := differential_ne_zero_of_length_le_two hf' hg' (sub_self _) (sub_self _) h.2 e
  rw [modelDifferential_sub_const hf,modelDifferential_sub_const hg] at h₄
  rw [modelDifferential_sub_const hf] at h₂
  rw [modelDifferential_sub_const hg] at h₃
  unfold modelDifferential at *
  rw [hd'] at h₁ h₂ h₃
  exact ⟨h₁,h₂,fun hz ↦ h₃ (h₄.resolve_left (not_not.mpr hz))⟩

end ComplexGeometry.holomorphicGerms
