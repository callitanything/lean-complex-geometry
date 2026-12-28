module

public import ComplexGeometry.Sheaf.Module.Tuple.TupleMatrix
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# The determinant of an ordered family in a finite frame
-/

public section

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

variable [DecidableEq I]

theorem IsFreeTuple.det_self (h : IsFreeTuple s) (hx : x ∈ U) :
    (h.matrix s x).det = 1 := by
  rw [h.matrix_self hx, Matrix.det_one]

theorem IsFreeTuple.det_change {t : I → onOpen N V}
    (h : IsFreeTuple s) (k : IsFreeTuple t) (w : I → onOpen N W)
    (hV : x ∈ V) (hU : x ∈ U) (hW : x ∈ W) :
    (h.matrix w x).det = (h.matrix t x).det * (k.matrix w x).det := by
  rw [h.matrix_change k w hV hU hW, Matrix.det_mul]

theorem IsFreeTuple.det_ne_zero_iff (h : IsFreeTuple s) (t : I → onOpen N V) (x : X) :
    (h.matrix t x).det ≠ 0 ↔ LinearIndependent ℂ (fun j ↦ h.value (t j) x) := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  rfl

end HolomorphicModule

end ComplexGeometry
