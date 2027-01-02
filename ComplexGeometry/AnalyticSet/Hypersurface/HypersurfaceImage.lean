module

import ComplexGeometry.AnalyticSet.Regular.RegularLocusPullback
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfacePullback
import ComplexGeometry.Topology.Map.Connected.ClosedImageDense
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover

/-!
# Every component above an irreducible hypersurface maps onto it
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {Z : Set M} {p : N → M}

theorem IsAnalyticHypersurface.image_component_preimage
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ N]
    (h : IsAnalyticHypersurface E Z) (hi : IsIrreducibleAnalyticSubset E Z)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (hc : IsClosedMap p)
    {S : Set N} (hs : S ∈ analyticComponents F (p ⁻¹' Z)) :
    p '' S = Z := by
  let H := h.preimage_of_localDiffeomorph hp
  have hregular (x : N) : x ∈ hypersurfaceRegularLocus F (p ⁻¹' Z) ↔
      p x ∈ hypersurfaceRegularLocus E Z := mem_regularLocus_preimage_iff (hp x)
  apply image_eq_of_open_over_dense hp.isOpenMap hc hs.1.1.analytic.isClosed hs.1.2
    h.closure_regularLocus (h.connected_regularLocus hi).isPreconnected
  · obtain ⟨x, hxS, hxR⟩ := (connected_of_mem_regularComponents
      (H.inter_component_mem_regularComponents hs)).nonempty
    exact ⟨x, hxS, (hregular x).mp hxR⟩
  · intro x hxS hxR
    have hxR' := (hregular x).mpr hxR
    have hu : ∀ T ∈ analyticComponents F (p ⁻¹' Z), T ≠ S → x ∉ T := by
      intro T hT hne hxT
      exact hne (H.eq_component_of_regular hT hs hxR' hxT hxS)
    filter_upwards [H.eventually_eq_of_unique_component hs hu] with y hy hyR
    exact hy.mp ((hregular y).mpr hyR).1

end ComplexGeometry
