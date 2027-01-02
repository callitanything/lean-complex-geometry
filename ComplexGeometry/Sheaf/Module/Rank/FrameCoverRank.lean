module

import ComplexGeometry.Sheaf.Module.Rank.ConnectedRank
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# Propagation of rank one to the entire base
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
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

variable [PreconnectedSpace X]
  (hcov : ∀ y : X, ∃ W : Opens X, y ∈ W ∧ ∃ (K : Type) (_ : Fintype K)
      (u : K → onOpen N W), IsFreeTuple u)

include hcov in
theorem IsFreeTuple.nonempty_frameCover_of_card_one (h : IsFreeTuple s)
    (hu : (U : Set X).Nonempty) (hr : Fintype.card I = 1) :
    Nonempty (FrameCover N X) := by
  classical
  have hc := hcov
  choose W hw K hK u hk using hcov
  have hcard (x : X) : @Fintype.card (K x) (hK x) = 1 := by
    let : Fintype (K x) := hK x
    exact ((h.card_eq_of_preconnected hc (hk x) hu ⟨x, hw x⟩).symm.trans hr)
  choose j hj using fun x : X ↦ (Fintype.card_eq_one_iff.mp (hcard x))
  refine ⟨{ domain := W
            indexAt := id
            mem_domain := hw
            frame := fun x ↦ u x (j x)
            basis := ?_ }⟩
  intro x
  let : Fintype (K x) := hK x
  let : Subsingleton (K x) := ⟨fun a b ↦ (hj x a).trans (hj x b).symm⟩
  exact (hk x).isFrame (j x)

omit [PreconnectedSpace X] in
theorem IsFreeTuple.card_pos_of_ne_zero (h : IsFreeTuple s)
    {t : onOpen N U} (ht : t ≠ 0) : 0 < Fintype.card I := by
  classical
  obtain ⟨f, hf⟩ := h.exists_coeff t
  by_contra hn
  have he : Fintype.card I = 0 := Nat.eq_zero_of_not_pos hn
  let : IsEmpty I := Fintype.card_eq_zero_iff.mp he
  apply ht
  simpa using hf.symm

end HolomorphicModule

end ComplexGeometry
