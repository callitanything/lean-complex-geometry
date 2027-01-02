module

import ComplexGeometry.Surface.Intersection.Twisted.EulerSum
import ComplexGeometry.Surface.Intersection.Twisted.EulerSign
import ComplexGeometry.Surface.LinePair.Frame.Euler
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.Intersection.Twisted.Area
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.Topology.ComplexEulerNumber

/-!
# The intersection bound in a Hermitian model
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open Bundle CategoryTheory TopologicalSpace
open scoped TauCeti.ComplexManifold ENat

variable {F X ι : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace X] [T2Space X] [ChartedSpace F X]
  [IsManifold 𝓘(ℂ,F) ∞ X] (d : finrank ℂ F = 2) (L : LineCocycle F X ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 300
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open Singular
variable [CompactSpace X]

/-- Estimate in a Hermitian model of dimension two. -/
theorem twisted_euler_hermitian (V : ∀ y : X, TangentSpace 𝓘(ℂ,F) y)
    (hv : HolomorphicField L V) (hfin : {y | V y = 0}.Finite) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) X
    let t := L.intersectionNumber d (otherLine L)
    t ≤ eulerChar X ∧ (t = eulerChar X ↔ ∀ x, V x ≠ 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) X
  let P := (complexFundamentalOrientation X (r := 1) d).evalFundamentalClass
    (real_dimension_of_complex (r := 1) d) integerCoefficients.{0} (ContinuousMap.id X)
  have hadd := euler_add L d (fun y ↦ V y)
    ((inCore_iff _ _).mpr (continuous_field L V hv)) hfin
  have he := congrArg P hadd
  rw [map_add] at he
  have hsum : eulerChar X = L.intersectionNumber d (otherLine L) +
      (P (complexEulerClass F (vectorCore L).Fiber (r := 1) d)).down := by
    rw [← eval_tangentEuler_eq_eulerChar (r := 1) d,
      ← SurfaceAnalysis.pair_euler_number d L (otherLine L)]
    exact congrArg ULift.down he
  have hs := field_euler_sign (r := 1) d L V hv hfin
  dsimp only
  rw [hsum, le_add_iff_nonneg_right, eq_comm, add_eq_left]
  exact hs

end ComplexGeometry.SurfaceIndex
