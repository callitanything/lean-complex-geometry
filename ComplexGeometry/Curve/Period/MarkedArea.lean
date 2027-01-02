module

import ComplexGeometry.Curve.Period.AreaCriterion
public import ComplexGeometry.Topology.Cohomology.Rational.PeriodCup
import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import ComplexGeometry.Algebra.Period.Area
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence

/-!
# A single area form for curves with a fixed topological model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular RationalCohomology

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {I X : Type} [Fintype I] [TopologicalSpace X]

/-- Mark the curve by a homeomorphism. Both the rational classes and
the coordinate on degree two are then fixed on the model. -/
theorem periodArea_ne_zero_of_homeomorph (e : B ≃ₜ X)
    (Q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
    {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    {z : I → ℂ} (hz : z ≠ 0)
    (h : ∑ i, z i • rationalToHolomorphic ℂ B 1 (pullback e.toContinuousMap 1 (x i)) = 0) :
    periodArea (fun i j ↦ Q (periodCup X (x i) (x j))) z ≠ 0 := by
  let R := (homeomorphPullback e 2).symm.trans Q
  let l := (homeomorphPullback e 1).trans (rationalCochainCoordinates B 1).symm
  let y := fun i ↦ l (x i)
  have hy : LinearIndependent ℚ y := hx.map' l.toLinearMap (LinearMap.ker_eq_bot.mpr l.injective)
  have hc (i : I) : rationalCochainCoordinates B 1 (y i) = pullback e.toContinuousMap 1 (x i) :=
    (rationalCochainCoordinates B 1).apply_symm_apply _
  have hr (i j : I) : Q (periodCup X (x i) (x j)) = R (rationalCup B 1 1 (y i) (y j)) := by
    change _ = R (periodCup B (pullback e.toContinuousMap 1 (x i))
      (pullback e.toContinuousMap 1 (x j)))
    rw [periodCup_pullback]
    exact (congrArg Q ((homeomorphPullback e 2).symm_apply_apply _)).symm
  simp_rw [hr]
  apply periodArea_ne_zero_of_relation R hy hz
  simp_rw [hc]
  exact h

end ComplexGeometry
