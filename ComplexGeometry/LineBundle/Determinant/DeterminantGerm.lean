module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleGermValue
public import ComplexGeometry.LineBundle.Determinant.DeterminantLine
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermEvaluation

/-!
# Detecting the exterior product by evaluating germs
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
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type*} (C : TupleCover N I ι)

variable {G : Type} [AddCommGroup G] [Module ℂ G] (e : DirectImage.GermEvaluation N x G)
  (he : ∀ {D : Opens X} (hx : x ∈ D) (f : HolomorphicFunction E D) (t : onOpen N D),
    e.app hx (f • t) = f ⟨x, hx⟩ • e.app hx t)

include he

theorem TupleCover.wedgeValue_ne_zero_of_germ (v : I → onOpen N U) (hu : x ∈ U)
    (hv : LinearIndependent ℂ (fun j ↦ e.app hu (v j))) :
    C.wedgeValue v x ≠ 0 := by
  apply (C.wedgeValue_ne_zero_iff v hu (C.mem_domain x)).mpr
  exact (C.basis (C.indexAt x)).linearIndependent_of_germ e he (C.mem_domain x) hu hv

theorem TupleCover.wedgeValue_ne_zero_iff_germ (v : I → onOpen N U) (hu : x ∈ U)
    {i : ι} (hi : x ∈ C.domain i)
    (hs : LinearIndependent ℂ (fun j ↦ e.app hi (C.frame i j))) :
    C.wedgeValue v x ≠ 0 ↔ LinearIndependent ℂ (fun j ↦ e.app hu (v j)) := by
  rw [C.wedgeValue_ne_zero_iff v hu hi]
  exact ((C.basis i).linearIndependent_germ_iff e he hi hu hs v).symm

end HolomorphicModule

end ComplexGeometry
