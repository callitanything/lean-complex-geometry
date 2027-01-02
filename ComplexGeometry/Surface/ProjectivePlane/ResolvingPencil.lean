module

import ComplexGeometry.Surface.ProjectivePlane.HyperplaneSquare
import ComplexGeometry.Surface.ProjectivePlane.PencilRuling
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair
import ComplexGeometry.Curve.Topology.CurveBetti

/-!
# A ruling with rational base on the blowup of a copy of the plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module PointBlowup

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem exists_pointBlowup_ruling (u : E ≃L[ℂ] ℂ × ℂ) :
    ∃ p : PointBlowup u (pencilCenter e) → RiemannSphere,
      IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p ∧
      Bijective (p ∘ exceptional u (pencilCenter e)) := by
  obtain ⟨D⟩ := nonempty_coordinate_pencil e u
  exact ⟨D.projection,ruling_of_coordinate_pencil e D,D.exceptional_degree_one.1⟩

theorem isRuledSurface_pointBlowup (u : E ≃L[ℂ] ℂ × ℂ) :
    IsRuledSurface E (PointBlowup u (pencilCenter e)) 0 := by
  obtain ⟨p,hp,_⟩ := exists_pointBlowup_ruling e u
  exact ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,finrank_eq_two u⟩,
    RiemannSphere,_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,p,
    (curveGenus_eq_zero_iff_sphere _).mpr ⟨Diffeomorph.refl _ _ _⟩,hp⟩

end ComplexGeometry.ProjectivePlane
