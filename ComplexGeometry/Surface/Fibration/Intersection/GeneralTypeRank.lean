module

public import ComplexGeometry.Surface.Fibration.Divisor.GeneralTypeGenus
public import ComplexGeometry.Surface.Fibration.Wronskian.CohomologyGrowth
public import ComplexGeometry.Surface.Intersection.Pairing.IsotropicRank

/-!
# Independence of the fibre and the canonical bundle on a surface of general type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (h : IsSurfaceOfGeneralType E X)

include hp hs h in
/-- The surface need not be minimal and the fibres need not be connected. -/
theorem IsSurfaceOfGeneralType.two_le_secondBetti_of_surjective :
    2 ≤ bettiNumber X 2 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have hi := (isNefOnCurves_fibre hp hs b h.1.dimension).canonical_intersection_pos
    h.1.dimension (unbounded_sections_fibre hp hs b) h
  rw [intersectionNumber_comm] at hi
  exact ((line (point b)).pullback hp).two_le_secondBetti_of_isotropic
    (canonicalLine E X) (fibre_line_square_zero hp hs b h.1.dimension) hi.ne'

end ComplexGeometry
