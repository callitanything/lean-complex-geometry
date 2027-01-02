module

import ComplexGeometry.Surface.ProjectivePlane.ProjectionRegular
import ComplexGeometry.Surface.ProjectivePlane.EmbeddedLines
import ComplexGeometry.Surface.Blowup.Pencil.RationalMember
import ComplexGeometry.Surface.Blowup.Pencil.OffCenter
import ComplexGeometry.Surface.ProjectivePlane.PencilMembership
import ComplexGeometry.Surface.Ruled.Bundle
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair

/-!
# The ruling of the blowup of the plane at the coordinate point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle PointBlowup

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] {u : E ≃L[ℂ] ℂ × ℂ}
  (D : PencilResolution u (pencilCenter e) (coordinate e 1) (coordinate e 2))

/-- All the strict transforms are embedded spheres, including the member
over infinity. -/
theorem exists_coordinate_pencil_fiber (b : RiemannSphere) :
    ∃ j : RiemannSphere → PointBlowup u (pencilCenter e), IsEmbeddedRationalCurve E j ∧
      range j = D.projection ⁻¹' {b} := by
  induction b using OnePoint.rec with
  | coe c =>
    exact D.exists_rational_fiber_of_member _ (embedded_pencilLine e 1 c)
      fun _ hy ↦ (D.projection_coe_iff c hy).trans (mem_pencilLine_finite e c hy).symm
  | infty =>
    exact D.exists_rational_fiber_of_member _ (embedded_pencilLine e 0 0)
      fun _ hy ↦ (D.projection_infinity_iff hy).trans (mem_pencilLine_infinity e hy).symm

variable [CompactSpace X]

/-- A holomorphic projective line bundle with its actual projection. -/
theorem ruling_of_coordinate_pencil :
    IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere D.projection :=
  isHolomorphicFiberBundle_of_rational_fibers D.holomorphic
    D.holomorphic.continuous.isProperMap (submersion_coordinate_pencil e D)
    (exists_coordinate_pencil_fiber e D) (finrank_eq_two u)

end ComplexGeometry.ProjectivePlane
