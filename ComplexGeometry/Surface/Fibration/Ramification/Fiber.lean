module

public import ComplexGeometry.Surface.Fibration.Ramification.Weight
public import ComplexGeometry.Surface.Elliptic.Vertical.FiberExcess
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# The divisorial critical part of a single fiber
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

abbrev fiberRamificationLine : LineCocycle E X
    (↥(divisorComponents (fiberDivisorSection hp b)) → X) :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.ramificationLine

abbrev fiberRamificationSection : (fiberRamificationLine hp hs b).sections :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.ramificationSection

theorem compact_fiberRamificationSection :
    IsCompactDivisor (fiberRamificationSection hp hs b) := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.weightedDivisor D.ramificationWeight

theorem fiberRamificationSection_support (x : X)
    (hx : (fiberRamificationSection hp hs b).val x = 0) : p x = b := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact (fiberDivisorSection_zero_iff hp b x).mp (D.weighted_subset D.ramificationWeight hx)

theorem fiberRamification_coeff (x y : X) :
    let R := fiberRamificationLine hp hs b
    let P := primitiveFiberLine hp hs b
    let A := fiberExcessLine hp hs b
    R.coeff (fiberRamificationSection hp hs b).val (R.indexAt x) y =
      P.coeff (primitiveFiberSection hp hs b).val (P.indexAt x) y ^
        (fiberMultiplicity hp hs b - 1) *
      A.coeff (fiberExcessSection hp hs b).val (A.indexAt x) y := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.ramification_coeff (fiberMultiplicity_pos hp hs b) x y

variable [T2Space X] (d : finrank ℂ E = 2)

theorem fiberRamification_square_nonpos :
    (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) ≤ 0 := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.ramificationWeight D.ramificationWeight
  rw [degree_eq_intersectionNumber] at he
  exact he.trans_le (D.fiber_nonpos hp b d _)

end ComplexGeometry
