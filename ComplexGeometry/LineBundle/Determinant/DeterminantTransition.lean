module

public import ComplexGeometry.LineBundle.Determinant.DeterminantLine
import ComplexGeometry.Sheaf.Module.Tuple.TupleDeterminant

/-!
# Comparison of the determinants in different systems of frames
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
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}

namespace TupleCover

variable (C : TupleCover N I ι) (D : TupleCover N I κ)
  {U V : Opens X} {i : ι} {j : κ} {x : X}

/-- Multiplier from the chosen frame of C to the chosen frame of D. -/
def detTransition (x : X) : ℂ := D.wedgeValue (C.frame (C.indexAt x)) x

theorem detTransition_mul_wedgeValue (v : I → onOpen N U) (hx : x ∈ U) :
    C.detTransition D x * C.wedgeValue v x = D.wedgeValue v x := by
  change ((D.basis (D.indexAt x)).matrix (C.frame (C.indexAt x)) x).det *
      ((C.basis (C.indexAt x)).matrix v x).det = ((D.basis (D.indexAt x)).matrix v x).det
  exact ((D.basis (D.indexAt x)).det_change (C.basis (C.indexAt x)) v
    (C.mem_domain x) (D.mem_domain x) hx).symm

theorem detTransition_ne_zero (x : X) : C.detTransition D x ≠ 0 := by
  have hm := C.detTransition_mul_wedgeValue D (D.frame (D.indexAt x)) (D.mem_domain x)
  have he : D.wedgeValue (D.frame (D.indexAt x)) x = 1 :=
    (D.basis (D.indexAt x)).det_self (D.mem_domain x)
  rw [he] at hm
  intro hz
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

end TupleCover

end HolomorphicModule

end ComplexGeometry
