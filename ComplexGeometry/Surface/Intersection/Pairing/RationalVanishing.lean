module

import ComplexGeometry.Surface.Intersection.Pairing.Projection
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-! # Vanishing of intersections from the rational first Chern class -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Torsion information at the level of cohomology suffices here. -/
theorem LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
    {ι κ : Type*} (L : LineCocycle E X ι) (hL : L.rationalFirstChern = 0)
    (d : finrank ℂ E = 2) (K : LineCocycle E X κ) : L.intersectionNumber d K = 0 := by
  rw [intersectionNumber_eq_eval_firstChern,(rationalize_eq_zero_iff L.firstChern).mp hL]
  rfl

end ComplexGeometry
