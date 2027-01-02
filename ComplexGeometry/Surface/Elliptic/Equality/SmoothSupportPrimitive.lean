module

import ComplexGeometry.Surface.Elliptic.Equality.PrimitiveRegularSupport
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.AnalyticSet.Regular.RegularCriterion

/-!
# A smooth connected support has a simple primitive equation
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (b : B) (hc : IsConnected (p ⁻¹' {b})) (hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b})

include hc hr

include hp hs in
omit [CompactSpace X] in
theorem irreducible_fiber_of_regularLocus :
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  obtain ⟨d,hd⟩ := exists_ne b
  obtain ⟨x,hx⟩ := hs d
  have he := isAnalyticHypersurface_fiber hp (b := b) ⟨x,hx ▸ hd⟩
  exact he.irreducible_iff_connected_regularLocus.mpr (hr.symm ▸ hc)

theorem isDefiningSection_primitiveFiber_of_regularLocus (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    IsDefiningSection (primitiveFiberSection hp hs b) (p ⁻¹' {b}) := by
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.isDefiningSection_primitive_of_regularLocus e (fiberDivisorSection_zero_iff hp b) hc hr

end ComplexGeometry
