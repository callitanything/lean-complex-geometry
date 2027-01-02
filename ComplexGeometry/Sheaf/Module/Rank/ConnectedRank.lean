module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank
public import Mathlib.Topology.LocallyConstant.Basic
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Rank of a holomorphic module over a connected base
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
/-- The cardinals agree even if the trivializing opens do not meet. -/
theorem IsFreeTuple.card_eq_of_preconnected {J : Type} [Fintype J]
    {t : J → onOpen N V} (h : IsFreeTuple s) (k : IsFreeTuple t)
    (hu : (U : Set X).Nonempty) (hv : (V : Set X).Nonempty) :
    Fintype.card I = Fintype.card J := by
  classical
  choose W hw K hK u hf using hcov
  let rank (x : X) : ℕ := @Fintype.card (K x) (hK x)
  have hlocal : IsLocallyConstant rank := (IsLocallyConstant.iff_eventually_eq rank).mpr (by
    intro x
    filter_upwards [(W x).isOpen.mem_nhds (hw x)] with y hy
    let : Fintype (K x) := hK x
    let : Fintype (K y) := hK y
    exact (hf y).card_eq (hf x) (hw y) hy)
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  let : Fintype (K a) := hK a
  let : Fintype (K b) := hK b
  calc
    Fintype.card I = rank a := h.card_eq (hf a) ha (hw a)
    _ = rank b := hlocal.apply_eq_of_preconnectedSpace a b
    _ = Fintype.card J := (hf b).card_eq k (hw b) hb

end HolomorphicModule

end ComplexGeometry
