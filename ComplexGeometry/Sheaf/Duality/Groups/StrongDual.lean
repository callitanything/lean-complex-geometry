module

public import ComplexGeometry.Sheaf.Duality.Groups.Comparison

/-!
# Dimension of the strong dual of a finite-dimensional space
-/

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison
noncomputable section
namespace ComplexGeometry.SerreDuality

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] {A : Atlas M}
  {F G : Serre.Coefficients A} {p q : ℕ}

theorem strongFinrank (h : Serre.Group A F q ≃L[ℂ] StrongDual ℂ (Serre.Group A G p))
    (hf : FiniteDimensional ℂ (Serre.Group A G p)) :
    Module.finrank ℂ (Serre.Group A F q) = Module.finrank ℂ (Serre.Group A G p) := by
  have e : Module.Dual ℂ (Serre.Group A G p) ≃ₗ[ℂ] StrongDual ℂ (Serre.Group A G p) :=
    LinearMap.toContinuousLinearMap
  rw [h.toLinearEquiv.finrank_eq, ← e.finrank_eq]
  exact Subspace.dual_finrank_eq

end ComplexGeometry.SerreDuality
