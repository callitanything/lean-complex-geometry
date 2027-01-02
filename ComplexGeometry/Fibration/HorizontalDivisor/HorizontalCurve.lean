module

import ComplexGeometry.AnalyticSet.Smooth.SmoothDisjointUnion
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface

/-!
# Smooth horizontal curves with finite fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] {p : X → B}

open scoped Function

/-- A closed smooth curve meeting every fiber in a finite set. Neither
connectedness nor surjectivity over the base is required. -/
structure IsSmoothHorizontalCurve (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (p : X → B) (D : Set X) : Prop where
  smooth : IsSmoothHypersurface ℂ E D
  finite : ∀ y, (D ∩ p ⁻¹' {y}).Finite

namespace IsSmoothHorizontalCurve

variable {D : Set X} {ι : Type*}

theorem iUnion_of_disjoint [Finite ι] {A : ι → Set X}
    (h : ∀ i, IsSmoothHorizontalCurve E p (A i)) (hd : Pairwise (Disjoint on A)) :
    IsSmoothHorizontalCurve E p (⋃ i, A i) := by
  refine ⟨IsSmoothHypersurface.iUnion_of_disjoint (fun i ↦ (h i).smooth) hd,fun y ↦ ?_⟩
  rw [iUnion_inter]
  exact finite_iUnion fun i ↦ (h i).finite y

theorem onTube [TopologicalSpace B] (h : IsSmoothHorizontalCurve E p D) (hp : Continuous p) (U : Opens B) :
    IsSmoothHorizontalCurve E (tubeProjection hp U) (Subtype.val ⁻¹' D) := by
  refine ⟨h.smooth.preimage_open _,fun y ↦ ?_⟩
  apply ((h.finite y.val).preimage
    (show Injective (Subtype.val : fiberTube hp U → X) from Subtype.val_injective).injOn).subset
  exact fun z hz ↦ ⟨hz.1,congrArg Subtype.val (show tubeProjection hp U z = y from hz.2)⟩

theorem finite_preimage (h : IsSmoothHorizontalCurve E p D) (y : B) :
    ((p ∘ (Subtype.val : D → X)) ⁻¹' {y}).Finite := by
  apply ((h.finite y).preimage (show Injective (Subtype.val : D → X) from
    Subtype.val_injective).injOn).subset
  exact fun z hz ↦ ⟨z.property,hz⟩

end IsSmoothHorizontalCurve

end ComplexGeometry
