module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameterProper
import ComplexGeometry.Fibration.BaseChange.Parameter.RootFiberHomeomorph
import ComplexGeometry.Topology.Map.Connected.ConnectedCentralFiber
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Connectedness of all fibers of the root parameter
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hc : ∀ z, z ≠ 0 → IsPreconnected (f ⁻¹' {z}))

include hc

theorem isPreconnected_fiber_of_ne_zero (z : ℂ) (hz : z ≠ 0) :
    IsPreconnected (D.parameter ⁻¹' {z}) := by
  obtain ⟨e, _⟩ := D.exists_fiberHomeomorph z hz
  let : PreconnectedSpace ↥(f ⁻¹' {z ^ D.multiplicity}) :=
    Subtype.preconnectedSpace (hc _ (pow_ne_zero _ hz))
  let : PreconnectedSpace ↥(D.parameter ⁻¹' {z}) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

variable [FiniteDimensional ℂ E] (ho : IsOpenMap f) (hp : IsProperMap (Set.rangeFactorization f))

include ho hp

theorem isPreconnected_fiber (z : ℂ) : IsPreconnected (D.parameter ⁻¹' {z}) := by
  by_cases hz : z = 0
  · subst z
    exact isPreconnected_fiber_of_ne (D.isOpenMap_parameter ho) (D.isProperMap_parameter hp) 0
      (fun w hw ↦ D.isPreconnected_fiber_of_ne_zero hc w hw)
  · exact D.isPreconnected_fiber_of_ne_zero hc z hz

end RootPresentation

end ComplexGeometry
