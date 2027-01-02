module

import ComplexGeometry.Surface.ProjectivePlane.ResolvingPencil
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.Surface.MinimalModel.Meromorphic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Negative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Algebraic dimension of a rational surface via the plane pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module ProjectivePlane

open scoped ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem algebraicDimension_eq_two_of_plane
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) (d : finrank ℂ E = 2) :
    algebraicDimension E X = 2 := by
  let u := (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [finrank_prod,d])).toContinuousLinearEquiv
  rw [← PointBlowup.algebraicDimension_eq u (pencilCenter e)]
  exact (isRuledSurface_pointBlowup e u).algebraicDimension_eq_two

omit [CompactSpace X] [ConnectedSpace X] in
theorem IsRationalSurface.algebraicDimension_eq_two (h : IsRationalSurface E X) :
    algebraicDimension E X = 2 := by
  obtain ⟨hX,Y,t,c,a,hT,hK,hC,⟨Z,t',c',a',ht,hk,hc,f,g,hf,hg⟩,⟨e⟩⟩ := h
  rw [← hf.algebraicDimension_eq hX.dimension.ge,hg.algebraicDimension_eq hX.dimension.ge]
  exact algebraicDimension_eq_two_of_plane e hX.dimension

end ComplexGeometry
