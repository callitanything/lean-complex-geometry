module

public import ComplexGeometry.Manifold.Embedding.EmbeddedChart
public import ComplexGeometry.Manifold.Submersion.SubmersionChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The chart on a regular level set
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E D : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace D B]

variable {p : M → B} {b : B}

namespace SubmersionChart

variable (C : SubmersionChart F E D p b)

/-- Range of the horizontal slice that stays inside the chosen source. -/
def slice : Set F :=
  {z | (z, chartAt D b b) ∈ C.coord.target ∧ C.coord.symm (z, chartAt D b b) ∈ C.source}

theorem isOpen_slice : IsOpen C.slice := by
  exact (C.coord.toOpenPartialHomeomorph.isOpen_inter_preimage_symm C.open_source).preimage
    (continuous_id.prodMk continuous_const)

/-- The first projection is the coordinate on the level set. -/
def levelChart : EmbeddedChart F E (p ⁻¹' {b}) where
  source := C.source
  target := C.slice
  toFun := fun y ↦ (C.coord y).1
  invFun := fun z ↦ C.coord.symm (z, chartAt D b b)
  open_source := C.open_source
  open_target := C.isOpen_slice
  regular := by
    exact (contDiff_fst.contMDiff.contMDiffOn).comp
      (C.coord.contMDiffOn_toFun.mono C.subset) (fun y hy ↦ C.coord.map_source (C.subset hy))
  regular_inv := by
    exact C.coord.contMDiffOn_invFun.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) (fun z hz ↦ hz.1)
  map_source := by
    intro y hy
    have hp : p y = b := hy.2
    have hcoord := (C.eq_iff hy.1).mp hp
    have ht := C.coord.map_source (C.subset hy.1)
    have heq : ((C.coord y).1, chartAt D b b) = C.coord y := by
      rw [← hcoord]
    change ((C.coord y).1, chartAt D b b) ∈ C.coord.target ∧
      C.coord.symm ((C.coord y).1, chartAt D b b) ∈ C.source
    rw [heq]
    exact ⟨ht, (C.coord.left_inv (C.subset hy.1)).symm ▸ hy.1⟩
  map_target := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    change p (C.coord.symm (z, chartAt D b b)) = b
    apply (C.eq_iff hz.2).mpr
    exact congrArg Prod.snd (C.coord.right_inv hz.1)
  left_inv := by
    intro y hy
    have hcoord := (C.eq_iff hy.1).mp hy.2
    have heq : ((C.coord y).1, chartAt D b b) = C.coord y := by
      rw [← hcoord]
    change C.coord.symm ((C.coord y).1, chartAt D b b) = y
    rw [heq]
    exact C.coord.left_inv (C.subset hy.1)
  right_inv := by
    intro z hz
    exact congrArg Prod.fst (C.coord.right_inv hz.1)

theorem levelChart_source : C.levelChart.source = C.source := by
  rfl

theorem levelChart_apply (x : M) : C.levelChart.toFun x = (C.coord x).1 := by
  rfl

end SubmersionChart

end ComplexGeometry
