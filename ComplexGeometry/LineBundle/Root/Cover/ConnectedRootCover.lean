module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootFiberConnected
import ComplexGeometry.Topology.Map.Connected.OneConnectedFiber
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Connectedness of the unramified cover above a connected domain
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem preimage_zero : D.parameter ⁻¹' {0} = D.projection ⁻¹' (f ⁻¹' {0}) := by
  ext r
  exact D.parameter_eq_zero_iff r

variable [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ E]
  (hc : ∀ z, z ≠ 0 → IsPreconnected (f ⁻¹' {z}))
  (ho : IsOpenMap f) (hp : IsProperMap (Set.rangeFactorization f)) (hz : ∃ x, f x = 0)

include hc ho hp hz

theorem isConnected_preimage_zero :
    IsConnected (D.projection ⁻¹' (f ⁻¹' {0})) := by
  rw [← D.preimage_zero]
  refine ⟨?_, D.isPreconnected_fiber hc ho hp 0⟩
  obtain ⟨x, hx⟩ := hz
  obtain ⟨r, hr⟩ := D.surjective_projection x
  exact ⟨r, (D.parameter_eq_zero_iff r).mpr (hr ▸ hx)⟩

theorem connectedSpace [ConnectedSpace M] : ConnectedSpace D.Cover := by
  obtain ⟨x, hx⟩ := hz
  have hpre : PreconnectedSpace D.Cover :=
    preconnectedSpace_of_preconnected_superset_fiber D.isLocalDiffeomorph_projection.isOpenMap
      D.isProperMap_projection.isClosedMap x
      (s := D.projection ⁻¹' (f ⁻¹' {0})) (by
        intro r hr
        change f (D.projection r) = 0
        change D.projection r = x at hr
        rw [hr]
        exact hx) (D.isConnected_preimage_zero hc ho hp ⟨x, hx⟩).isPreconnected
  obtain ⟨r, _⟩ := D.surjective_projection x
  exact ConnectedSpace.mk (toPreconnectedSpace := hpre) ⟨r⟩

end RootPresentation

end ComplexGeometry
