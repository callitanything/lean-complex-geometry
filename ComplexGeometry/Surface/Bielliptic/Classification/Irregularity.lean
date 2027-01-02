module

import ComplexGeometry.Surface.Bielliptic.Presentation.Pullback
import ComplexGeometry.Sheaf.Period.Translation.RotationBound
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductAction

/-!
# The irregularity of a bi-elliptic surface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance 100] productCharts

variable {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]

theorem IsBiellipticSurface.finrank_holomorphicCohomology_one (h : IsBiellipticSurface E Y) :
    Module.finrank ℂ (holomorphicCohomology E Y 1) = 1 := by
  let := h.1.manifold
  let := h.1.hausdorff
  let := h.1.compact
  let := h.1.connected
  have hlower : 1 ≤ Module.finrank ℂ (holomorphicCohomology E Y 1) := by
    have hb := firstBetti_le_twice_irregularity E Y
    have hbetti : bettiNumber Y 1 = 2 := h.2.1
    rw [hbetti] at hb
    by_contra hn
    have hz : Module.finrank ℂ (holomorphicCohomology E Y 1) = 0 := by omega
    simp [hz] at hb
  obtain ⟨m, d, π, _, hπ, hcover, hcard, _⟩ := h.exists_product_cover
  obtain ⟨v, q, t, hq, ht, he⟩ := hπ.exists_coupled_action
  have hu := finrank_holomorphicFirst_le_one_of_rotation
    (hπ.localDiffeomorph.contMDiff.comp v.contMDiff) (Nat.zero_lt_of_lt d.nontrivial) ht hq he
    (hπ.injective_holomorphicFirstPullback hcover hcard v)
  exact Nat.le_antisymm hu hlower

end ComplexGeometry
