module

import ComplexGeometry.Sheaf.Finite.Cover.CoverPullback
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Pullback in degree one along a compact local biholomorphism
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {N M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace M] [ChartedSpace E M]
  [T2Space N] [T2Space M] [CompactSpace N] [Nonempty N] [PreconnectedSpace M]
  {p : N → M} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)

theorem injective_holomorphicFirstPullback_of_compact_localDiffeomorph :
    Injective (holomorphicCohomologyPullback hp.contMDiff 1) := by
  obtain ⟨d, hd, hloc⟩ := exists_finite_local_sheets hp
  have hcard (y : M) : Nat.card {x : N // p x = y} = d := by
    obtain ⟨U, σ, hU, hy, hσ, he⟩ := hloc y
    obtain ⟨e, _⟩ := he y hy
    rw [← Nat.card_congr e, Nat.card_fin]
  exact injective_holomorphicFirstPullback_of_finite_cover hp
    (isLocalHomeomorph_iff_isCoveringMap.mp hp.isLocalHomeomorph) hd hcard

end ComplexGeometry
