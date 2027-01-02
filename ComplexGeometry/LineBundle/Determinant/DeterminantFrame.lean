module

public import ComplexGeometry.LineBundle.Determinant.DeterminantSection
import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
import ComplexGeometry.Sheaf.Module.Tuple.TupleDeterminantTest
import ComplexGeometry.Sheaf.Module.Tuple.TupleDeterminant

/-!
# A local tuple is a frame exactly where its determinant never vanishes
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
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}

namespace TupleCover

variable (C : TupleCover N I ι) (D : TupleCover N I κ)
  {U V : Opens X} {i : ι} {j : κ} {x : X}

theorem isFreeTuple_iff_wedgeValue (v : I → onOpen N U) :
    IsFreeTuple v ↔ ∀ x ∈ U, C.wedgeValue v x ≠ 0 := by
  constructor
  · intro h x hx
    change ((C.basis (C.indexAt x)).matrix v x).det ≠ 0
    intro hz
    have he := (C.basis (C.indexAt x)).det_change h (C.frame (C.indexAt x))
      hx (C.mem_domain x) (C.mem_domain x)
    rw [(C.basis (C.indexAt x)).det_self (C.mem_domain x), hz, zero_mul] at he
    exact one_ne_zero he
  · intro hn
    apply isFreeTuple_of_locally_bijective
    intro x hx
    refine ⟨C.domain (C.indexAt x), C.mem_domain x, ?_⟩
    intro V e j
    apply (C.basis (C.indexAt x)).bijective_of_det_ne_zero v j e
    intro y hy
    have hz := (C.detLine.coeff_eq_zero_iff (C.wedgeValue v) (j hy)).not.mpr (hn y (e hy))
    rw [C.coeff_wedgeValue v (e hy) (j hy)] at hz
    exact hz

theorem isFreeTuple_iff_wedgeSection (v : I → onOpen N ⊤) :
    IsFreeTuple v ↔ ∀ x, (C.wedgeSection v).val x ≠ 0 := by
  simpa [wedgeSection] using C.isFreeTuple_iff_wedgeValue v

end TupleCover

end HolomorphicModule

end ComplexGeometry
