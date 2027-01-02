module

import ComplexGeometry.Curve.Period.SingularArea
import ComplexGeometry.Curve.Period.CombinationMap
import ComplexGeometry.Topology.Cohomology.Rational.WeightedArea
public import ComplexGeometry.Algebra.Period.Area
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.CochainRestriction
public import ComplexGeometry.Topology.Cohomology.Rational.Cup

/-!
# Nonzero holomorphic relations have nonzero area
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate
open HomologicalComplex
open Singular

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {I : Type} [Fintype I]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates on rational singular chains. The holomorphic comparison
uses restriction to integral simplices. -/
theorem periodArea_ne_zero_of_relation (Q : RationalCohomology B 2 ≃ₗ[ℚ] ℚ)
    {x : I → RationalCohomology B 1} (hx : LinearIndependent ℚ x)
    {z : I → ℂ} (hz : z ≠ 0)
    (h : ∑ i, z i • rationalToHolomorphic ℂ B 1 (rationalCochainCoordinates B 1 (x i)) = 0) :
    periodArea (fun i j ↦ Q (rationalCup B 1 1 (x i) (x j))) z ≠ 0 := by
  intro hq
  choose a ha using fun i ↦ moduleCat_homologyπ_surjective (rationalCochains B) 1 (x i)
  obtain ⟨w,hw⟩ := exists_area_witness Q a z (by simp_rw [ha]; exact hq)
  let y := fun i ↦ rationalCochainCoordinates B 1 (x i)
  let b := fun i ↦ rationalCocycle (a i)
  have hy : LinearIndependent ℚ y :=
    hx.map' (rationalCochainCoordinates B 1).toLinearMap
      (LinearMap.ker_eq_bot.mpr (rationalCochainCoordinates B 1).injective)
  have hb : ∀ i, ordinaryClass (TopCat.of B) ℚ 1 (b i) = rationalCohomologyEquiv B 1 (y i) := by
    intro i
    unfold y b
    rw [rationalCohomologyEquiv_coordinates,ordinaryClass_rationalCocycle,ha]
  apply hz
  apply zero_of_complexCombination b y z hb hy
  apply ordinaryClass_zero_of_area _ w hw
  exact (holomorphic_complexCombination b y z hb LinearMap.id).trans h

end ComplexGeometry
