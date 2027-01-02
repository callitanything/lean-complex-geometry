module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleCover
public import ComplexGeometry.Sheaf.Module.Tuple.TupleDeterminant
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Sheaf.Module.Tuple.TupleMatrix

/-!
# The determinant line of a locally free holomorphic module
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

/-- Take the determinant of the matrix expressing each source frame
in the target frame. This includes rank zero. -/
def detLine : LineCocycle E X ι where
  domain := C.domain
  indexAt := C.indexAt
  mem_domain := C.mem_domain
  factor a b y := ((C.basis b).matrix (C.frame a) y).det
  regular a b := (C.basis b).contMDiffOn_det (C.frame a)
  self a _ ha := (C.basis a).det_self ha
  comp a b c _ ha hb hc := (C.basis c).det_change (C.basis b) (C.frame a) hb hc ha

/-- The determinant of the coefficients in the preferred frame. -/
def wedgeValue (v : I → onOpen N U) (x : X) : ℂ :=
  ((C.basis (C.indexAt x)).matrix v x).det

theorem coeff_wedgeValue (v : I → onOpen N U) (hx : x ∈ U) (hi : x ∈ C.domain i) :
    C.detLine.coeff (C.wedgeValue v) i x = ((C.basis i).matrix v x).det := by
  change ((C.basis i).matrix (C.frame (C.indexAt x)) x).det *
    ((C.basis (C.indexAt x)).matrix v x).det = ((C.basis i).matrix v x).det
  exact ((C.basis i).det_change (C.basis (C.indexAt x)) v (C.mem_domain x) hi hx).symm

theorem wedgeValue_ne_zero_iff (v : I → onOpen N U) (hx : x ∈ U) (hi : x ∈ C.domain i) :
    C.wedgeValue v x ≠ 0 ↔ LinearIndependent ℂ (fun j ↦ (C.basis i).value (v j) x) := by
  calc
    C.wedgeValue v x ≠ 0 ↔ C.detLine.coeff (C.wedgeValue v) i x ≠ 0 :=
      (C.detLine.coeff_eq_zero_iff (C.wedgeValue v) hi).not.symm
    _ ↔ _ := by
      rw [C.coeff_wedgeValue v hx hi, (C.basis i).det_ne_zero_iff]

end TupleCover

end HolomorphicModule

end ComplexGeometry
