module

import ComplexGeometry.Divisor.Reduced.ReducedPowerIso
import ComplexGeometry.LineBundle.Root.Component.PowerTrivial
import ComplexGeometry.LineBundle.Canonical.Jacobian
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Root.Presentation.Projection
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Canonical powers with zeros confined to the central fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {f : M → ℂ} (D : RootPresentation E f)
  [FiniteDimensional ℂ E] [PreconnectedSpace M]

theorem isTrivial_pullback_of_supported (hr : D.IsReduced)
    (hZ : IsAnalyticHypersurface E (f ⁻¹' {0})) (hi : IsIrreducibleAnalyticSubset E (f ⁻¹' {0}))
    {κ : Type} {K : LineCocycle E M κ} {u : K.sections}
    (hu : u ≠ 0) (hs : ∀ x, u.val x = 0 → f x = 0) :
    (K.pullback D.isLocalDiffeomorph_projection.contMDiff).IsTrivial := by
  have hred : D.line.IsReducedSection D.sectionOf (f ⁻¹' {0}) := hr
  obtain ⟨n, e, _⟩ := hred.exists_powerIso hZ hi hu hs
  exact D.isTrivial_pullback_of_powerIso e

theorem mem_trivialDegrees_of_supported (hr : D.IsReduced)
    (hZ : IsAnalyticHypersurface E (f ⁻¹' {0})) (hi : IsIrreducibleAnalyticSubset E (f ⁻¹' {0}))
    {m : ℤ} {u : ((canonicalLine E M).power m).sections}
    (hu : u ≠ 0) (hs : ∀ x, u.val x = 0 → f x = 0) :
    m ∈ trivialDegrees E D.Cover := by
  apply (isTrivial_canonicalLine_power_iff E D.Cover m).mp
  apply (jacobianPowerIso D.isLocalDiffeomorph_projection m).isTrivial_iff.mp
  exact D.isTrivial_pullback_of_supported hr hZ hi hu hs

end RootPresentation

end ComplexGeometry
