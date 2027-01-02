module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleReindex
import ComplexGeometry.Sheaf.Module.Rank.ConnectedRank
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# A cover by finite frames of prescribed rank
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))

/-- A choice of finite local frames with one common index type. -/
structure TupleCover (I : Type) [Fintype I] (ι : Type*) where
  domain : ι → Opens X
  indexAt : X → ι
  mem_domain : ∀ x, x ∈ domain (indexAt x)
  frame : ∀ i, I → onOpen N (domain i)
  basis : ∀ i, IsFreeTuple (frame i)

variable {N} {I : Type} [Fintype I] {U : Opens X} {s : I → onOpen N U}

theorem IsFreeTuple.nonempty_tupleCover [PreconnectedSpace X]
    (hcov : ∀ y : X, ∃ W : Opens X, y ∈ W ∧ ∃ (K : Type) (_ : Fintype K)
      (u : K → onOpen N W), IsFreeTuple u)
    (h : IsFreeTuple s) (hu : (U : Set X).Nonempty) :
    Nonempty (TupleCover N I X) := by
  classical
  have hex (y : X) : ∃ W : Opens X, y ∈ W ∧
      ∃ t : I → onOpen N W, IsFreeTuple t := by
    obtain ⟨W, hy, K, hK, u, hfree⟩ := hcov y
    let : Fintype K := hK
    have hc := h.card_eq_of_preconnected hcov hfree hu ⟨y, hy⟩
    let e : I ≃ K := Fintype.equivOfCardEq hc
    exact ⟨W, hy, u ∘ e, hfree.reindex e⟩
  choose W hw t ht using hex
  exact ⟨{ domain := W, indexAt := id, mem_domain := hw, frame := t, basis := ht }⟩

end HolomorphicModule

end ComplexGeometry
