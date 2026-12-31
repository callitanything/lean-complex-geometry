module

public import ComplexGeometry.Surface.Elliptic.Vertical.PrimitiveExcess
public import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection

/-!
# The excess over each reduced fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle LineCocycle.IsCompactDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (b : B)

abbrev fiberExcessLine : LineCocycle E X
    (↥(divisorComponents (fiberDivisorSection hp b)) → X) :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.excessLine

abbrev fiberExcessSection : (fiberExcessLine hp hs b).sections :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.excessSection

theorem compact_fiberExcessSection : IsCompactDivisor (fiberExcessSection hp hs b) := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.compact_excessSection

theorem fiberExcessSection_support (x : X) (hx : (fiberExcessSection hp hs b).val x = 0) :
    p x = b := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact (fiberDivisorSection_zero_iff hp b x).mp (D.excess_subset hx)

variable [T2Space X] (d : finrank ℂ E = 2)

theorem fiberExcess_square_nonpos :
    (fiberExcessLine hp hs b).intersectionNumber d (fiberExcessLine hp hs b) ≤ 0 := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.primitiveExcess D.primitiveExcess
  rw [degree_eq_intersectionNumber] at he
  exact he.trans_le (D.fiber_nonpos hp b d _)

/-- On a connected fiber the excess can be isotropic only if it is empty. -/
theorem fiberExcessSection_ne_zero_of_square_eq_zero (hc : IsConnected (p ⁻¹' {b}))
    (hz : (fiberExcessLine hp hs b).intersectionNumber d (fiberExcessLine hp hs b) = 0)
    (x : X) : (fiberExcessSection hp hs b).val x ≠ 0 := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.primitiveExcess D.primitiveExcess
  rw [degree_eq_intersectionNumber] at he
  obtain ⟨k,hk⟩ := (D.fiber_eq_zero_iff hp b d hc _).mp (he.symm.trans hz)
  exact D.excessSection_ne_zero_of_proportional hk x

end ComplexGeometry
