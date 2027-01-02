module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleValueChange
import ComplexGeometry.Manifold.Derivative.MatrixDeterminant
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleValue

/-!
# The transition matrix of two finite frames
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

variable {J K : Type}

/-- The columns are the coordinates of the given sections at the point. -/
def IsFreeTuple.matrix (h : IsFreeTuple s) (v : J → onOpen N V) (x : X) : Matrix I J ℂ :=
  Matrix.of fun i j ↦ h.value (v j) x i

theorem IsFreeTuple.matrix_self [DecidableEq I] (h : IsFreeTuple s) (hx : x ∈ U) :
    h.matrix s x = 1 := by
  ext i j
  simp [IsFreeTuple.matrix, h.value_self hx, Matrix.one_apply]

theorem IsFreeTuple.matrix_change [Fintype J] {t : J → onOpen N V}
    (h : IsFreeTuple s) (k : IsFreeTuple t) (w : K → onOpen N W)
    (hV : x ∈ V) (hU : x ∈ U) (hW : x ∈ W) :
    h.matrix w x = h.matrix t x * k.matrix w x := by
  classical
  ext i j
  change h.value (w j) x i = ∑ k', h.value (t k') x i * k.value (w j) x k'
  exact (k.value_change (w j) h hV hU hW i)

theorem IsFreeTuple.contMDiffOn_det [DecidableEq I] (h : IsFreeTuple s) (t : I → onOpen N V) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y ↦ (h.matrix t y).det) (↑V ∩ ↑U) := by
  apply contMDiffOn_matrix_det
  intro i j
  exact h.contMDiffOn_value (t j) i

end HolomorphicModule

end ComplexGeometry
