module

public import ComplexGeometry.Sheaf.Module.Tuple.TupleMatrix
import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction

/-!
# Coefficient matrices of ordered families before evaluation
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

/-- The matrix in the ring of holomorphic functions on a common open. -/
def IsFreeTuple.coeffMatrix (h : IsFreeTuple s) (v : I → onOpen N V)
    (e : W ≤ U) (j : W ≤ V) : Matrix I I (HolomorphicFunction E W) :=
  Matrix.of fun i l ↦ h.coeff e (HolomorphicModule.restrict N j (v l)) i

theorem IsFreeTuple.det_coeffMatrix [DecidableEq I] (h : IsFreeTuple s) (v : I → onOpen N V)
    (e : W ≤ U) (j : W ≤ V) (y : W) :
    ((h.coeffMatrix v e j).det) y = (h.matrix v y.val).det := by
  let ev : HolomorphicFunction E W →+* ℂ :=
    { toFun := fun g ↦ g y
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  change ev ((h.coeffMatrix v e j).det) = _
  rw [ev.map_det]
  congr 1
  ext a b
  exact (h.value_eq (v b) j e y.property a).symm

theorem IsFreeTuple.coeff_expansion (h : IsFreeTuple s) (v : I → onOpen N V)
    (e : W ≤ U) (j : W ≤ V) (f : I → HolomorphicFunction E W) :
    h.coeff e (∑ i, f i • HolomorphicModule.restrict N j (v i)) =
      (h.coeffMatrix v e j).mulVec f := by
  classical
  ext k
  simp [IsFreeTuple.coeffMatrix, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]

end HolomorphicModule

end ComplexGeometry
