module

public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Transport of preferred tangent coordinates to an equivalent model
-/

@[expose] public noncomputable section

open Bundle Filter Function Module Set IsManifold
open scoped Topology Manifold ContDiff
namespace ComplexGeometry

namespace SurfaceIndex

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  (L : E ≃L[ℂ] F)

/-- Retain the original chart domains and postcompose their coordinates by `L`. -/
@[instance_reducible]
def rechart (X : Type) [TopologicalSpace X] [ChartedSpace E X] : ChartedSpace F X where
  atlas := (fun e : OpenPartialHomeomorph X E ↦ e.transHomeomorph L.toHomeomorph) '' atlas E X
  chartAt x := (chartAt E x).transHomeomorph L.toHomeomorph
  mem_chart_source x := mem_chart_source E x
  chart_mem_atlas x := ⟨_, chart_mem_atlas E x, rfl⟩

variable [IsManifold 𝓘(ℂ, E) ∞ X]

theorem chartTransition {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) :
    ContDiffOn ℂ ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, E)) he he').1
  apply h.mono
  intro z hz
  exact ⟨hz, z, rfl⟩

theorem rechart_isManifold :
    letI := rechart L X
    IsManifold 𝓘(ℂ, F) ∞ X := by
  let := rechart L X
  apply isManifold_of_contDiffOn 𝓘(ℂ, F) ∞ X
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := chartTransition he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, id_comp, comp_id]
  refine L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn ?_)
  intro y hy
  exact hy

theorem coordChange_apply {x y : X} (h : y ∈ (chartAt E x).source)
    (v : E) :
    letI := rechart L X
    letI := rechart_isManifold (X := X) L
    tangentCoordChange 𝓘(ℂ, F) y x y (L v) = L (tangentCoordChange 𝓘(ℂ, E) y x y v) := by
  let := rechart L X
  let := rechart_isManifold (X := X) L
  let a := chartAt E y
  let b := chartAt E x
  have ht : a y ∈ (a.symm ≫ₕ b).source := by
    have hy : y ∈ a.source := mem_chart_source E y
    exact ⟨a.map_source hy, by change a.symm (a y) ∈ b.source; rwa [a.left_inv hy]⟩
  have hc := chartTransition (chart_mem_atlas E y) (chart_mem_atlas E x)
  have hd : DifferentiableAt ℂ (b ∘ a.symm) (a y) :=
    (hc.contDiffAt ((a.symm ≫ₕ b).open_source.mem_nhds ht)).differentiableAt (by simp)
  have hd' : HasFDerivAt (b ∘ a.symm) (fderiv ℂ (b ∘ a.symm) (a y)) (L.symm (L (a y))) := by
    rw [L.symm_apply_apply]
    exact hd.hasFDerivAt
  have hcomp := L.hasFDerivAt.comp _ (hd'.comp _ L.symm.hasFDerivAt)
  simp only [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℂ (L ∘ (b ∘ a.symm) ∘ L.symm) (L (a y)) (L v) =
    L (fderiv ℂ (b ∘ a.symm) (a y) v)
  rw [hcomp.fderiv]
  change L (fderiv ℂ (b ∘ a.symm) (a y) (L.symm (L v))) = _
  rw [L.symm_apply_apply]

end SurfaceIndex
end ComplexGeometry
