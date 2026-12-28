module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank

/-!
# Coordinates of a section in a finite frame on a smaller open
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

/-- Local coordinates with respect to the restricted frame. -/
def IsFreeTuple.coeff (h : IsFreeTuple s) (e : V ≤ U) :
    onOpen N V ≃ₗ[HolomorphicFunction E V] (I → HolomorphicFunction E V) :=
  (h.restrict e).basis.equivFun

theorem IsFreeTuple.sum_coeff (h : IsFreeTuple s) (e : V ≤ U) (t : onOpen N V) :
    ∑ i, h.coeff e t i • HolomorphicModule.restrict N e (s i) = t := by
  simpa [IsFreeTuple.coeff, IsFreeTuple.basis] using (h.restrict e).basis.sum_equivFun t

theorem IsFreeTuple.coeff_sum (h : IsFreeTuple s) (e : V ≤ U)
    (f : I → HolomorphicFunction E V) :
    h.coeff e (∑ i, f i • HolomorphicModule.restrict N e (s i)) = f := by
  simpa [IsFreeTuple.coeff, IsFreeTuple.basis] using
    (h.restrict e).basis.equivFun.apply_symm_apply f

theorem IsFreeTuple.coeff_self [DecidableEq I] (h : IsFreeTuple s) (e : V ≤ U) (j i : I) :
    h.coeff e (HolomorphicModule.restrict N e (s j)) i = if i = j then 1 else 0 := by
  simpa [IsFreeTuple.coeff, IsFreeTuple.basis, eq_comm] using
    (h.restrict e).basis.equivFun_self j i

end HolomorphicModule

end ComplexGeometry
