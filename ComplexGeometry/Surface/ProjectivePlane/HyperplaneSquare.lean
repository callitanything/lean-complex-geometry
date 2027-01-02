module

import ComplexGeometry.Surface.ProjectivePlane.TransverseCoordinates
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.Local.TransverseLength

/-!
# Self-intersection of the plane hyperplane and resolution at one point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem hyperplane_square (d : finrank ℂ E = 2) :
    (hyperplane.pullback e.contMDiff).intersectionNumber d (hyperplane.pullback e.contMDiff) = 1 := by
  classical
  let u := (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [finrank_prod,d])).toContinuousLinearEquiv
  have hz := commonZeros_coordinate e
  have hf : (commonZeros (coordinate e 1) (coordinate e 2)).Finite := by
    rw [hz]
    exact finite_singleton _
  have hx := (coordinate_common_iff e (pencilCenter e)).mpr rfl
  have hi := (localIntersection_eq_one_iff u hx.1 hx.2).mpr (injective_coordinate_pair e)
  have hc : hf.toFinset = {pencilCenter e} := by ext; simp [hz]
  rw [intersectionNumber_eq_sum_commonZeros d
    ((hyperplane.pullback e.contMDiff).dense_nonzero (coordinate_ne_zero e 1)) hf,
    hc,Finset.sum_singleton,hi,Nat.cast_one]

/-- One blowup resolves the ratio of the last two coordinates. -/
theorem nonempty_coordinate_pencil (u : E ≃L[ℂ] ℂ × ℂ) :
    Nonempty (PointBlowup.PencilResolution u (pencilCenter e)
      (coordinate e 1) (coordinate e 2)) :=
  PointBlowup.nonempty_pencilResolution u _ _ _ (hyperplane_square e _)
    (commonZeros_coordinate e) (injective_coordinate_pair e)

end ComplexGeometry.ProjectivePlane
