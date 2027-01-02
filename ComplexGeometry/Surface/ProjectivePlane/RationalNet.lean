module

import ComplexGeometry.Manifold.Chart.RechartEquiv
import ComplexGeometry.Surface.ProjectivePlane.NetModification
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.ProjectivePlane.Atlas
import ComplexGeometry.Surface.ProjectivePlane.Compact
import ComplexGeometry.Surface.ProjectivePlane.Separation

/-!
# A generated net of square one on a modification proves rationality
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle SurfaceIndex

open scoped ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z]
  [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] {π : Z → X}
  {ι : Type*} {H : LineCocycle E Z ι}

theorem isRationalSurface_of_triple_on_modification (d : finrank ℂ E = 2)
    (hπ : IsModificationOffFinite E π) (hu : H.intersectionNumber d H = 1)
    (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0) :
    IsRationalSurface E X := by
  let e₀ : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  let L := e₀.symm
  let c := rechart L ProjectivePlane
  let a := rechart_isManifold (X := ProjectivePlane) L
  let e : ProjectivePlane ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane :=
    (rechartEquiv L ProjectivePlane).symm
  exact ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,
    ProjectivePlane,_,c,a,inferInstance,inferInstance,inferInstance,
    ⟨Z,_,_,inferInstance,inferInstance,inferInstance,inferInstance,π,_,hπ,
      isModificationOffFinite_threeSectionMap b h e hu⟩,⟨e⟩⟩

end ComplexGeometry
