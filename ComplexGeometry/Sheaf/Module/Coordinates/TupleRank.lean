module

public import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Rank of a finite local frame and the case of a single generator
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
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- The local sections form a basis over the ring of holomorphic functions. -/
def IsFreeTuple.basis (h : IsFreeTuple s) : Module.Basis I (HolomorphicFunction E U) (onOpen N U) :=
  Module.Basis.mk h.2.linearIndependent h.span_eq_top.ge

theorem IsFreeTuple.card_eq {J : Type} [Fintype J] {t : J → onOpen N V}
    (h : IsFreeTuple s) (k : IsFreeTuple t) (hx : x ∈ U) (hy : x ∈ V) :
    Fintype.card I = Fintype.card J := by
  let W : Opens X := U ⊓ V
  have hW : x ∈ W := ⟨hx, hy⟩
  let : Nontrivial (HolomorphicFunction E W) := ⟨⟨0, 1, by
    intro he
    have hval := congrArg (fun f : HolomorphicFunction E W ↦ f ⟨x, hW⟩) he
    exact zero_ne_one hval⟩⟩
  have h1 := (h.restrict (inf_le_left : W ≤ U)).basis
  have h2 := (k.restrict (inf_le_right : W ≤ V)).basis
  exact (Module.finrank_eq_card_basis h1).symm.trans (Module.finrank_eq_card_basis h2)

theorem IsFreeTuple.isFrame [Subsingleton I] (h : IsFreeTuple s) (i : I) :
    IsFrame N (s i) := by
  classical
  let : Unique I := ⟨⟨i⟩, fun j ↦ Subsingleton.elim j i⟩
  intro V v
  constructor
  · intro g k he
    apply sub_eq_zero.mp
    apply h.2 v (f := fun _ ↦ g - k) ?_ i
    change (∑ j : I, (g - k) • HolomorphicModule.restrict N v (s j)) = 0
    simpa only [Fintype.sum_unique, Subsingleton.elim default i, sub_smul, sub_eq_zero] using he
  · intro t
    obtain ⟨g, hg⟩ := (h.restrict v).exists_coeff t
    refine ⟨g i, ?_⟩
    simpa only [Fintype.sum_unique, Subsingleton.elim default i] using hg

end HolomorphicModule

end ComplexGeometry
