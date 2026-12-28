module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleCoordinates

/-!
# Coordinates under restriction and change of finite frame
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

theorem IsFreeTuple.coeff_restrict (h : IsFreeTuple s) (e : V ≤ U)
    (j : W ≤ V) (t : onOpen N V) (i : I) :
    h.coeff (j.trans e) (HolomorphicModule.restrict N j t) i =
      holomorphicRestrict j (h.coeff e t i) := by
  classical
  have ht := congrArg (HolomorphicModule.restrict N j) (h.sum_coeff e t)
  simp only [map_sum, map_smulₛₗ, restrict_restrict] at ht
  have hc := h.coeff_sum (j.trans e) (fun k ↦ holomorphicRestrict j (h.coeff e t k))
  rw [ht] at hc
  exact congrFun hc i

theorem IsFreeTuple.coeff_change (h : IsFreeTuple s) (e : V ≤ U)
    {J : Type} [Fintype J] {u : J → onOpen N Z} (k : IsFreeTuple u) (d : V ≤ Z)
    (t : onOpen N V) (j : J) :
    k.coeff d t j =
      ∑ i, k.coeff d (HolomorphicModule.restrict N e (s i)) j * h.coeff e t i := by
  classical
  conv_lhs => rw [← h.sum_coeff e t, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end HolomorphicModule

end ComplexGeometry
