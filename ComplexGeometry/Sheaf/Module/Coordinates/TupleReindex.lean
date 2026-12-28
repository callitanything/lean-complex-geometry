module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank

/-!
# Reindexing a finite frame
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

theorem IsFreeTuple.reindex (h : IsFreeTuple s) {J : Type} [Fintype J] (e : J ≃ I) :
    IsFreeTuple (s ∘ e) := by
  classical
  constructor
  · intro W k t x hx
    obtain ⟨T, l, ht, hl⟩ := h.1 k t x hx
    refine ⟨T, l, ht, ?_⟩
    change _ ∈ Oka.Stein.Thickening.spanAt N (s ∘ e) (l.trans k)
    change _ ∈ Submodule.span _ (Set.range (fun j ↦ rst N (l.trans k) (s (e j))))
    change _ ∈ Submodule.span _ (Set.range (fun i ↦ rst N (l.trans k) (s i))) at hl
    have hr : Set.range (fun j ↦ rst N (l.trans k) (s (e j))) =
        Set.range (fun i ↦ rst N (l.trans k) (s i)) := by
      change Set.range ((fun i ↦ rst N (l.trans k) (s i)) ∘ e) = _
      exact e.surjective.range_comp _
    rw [hr]
    exact hl
  · intro W k f hf j
    have hi := ((h.restrict k).2.linearIndependent).comp e e.injective
    apply (Fintype.linearIndependent_iff.mp hi) f ?_ j
    exact hf

theorem IsFreeTuple.exists_fin (h : IsFreeTuple s) {n : ℕ} (hn : Fintype.card I = n) :
    ∃ t : Fin n → onOpen N U, IsFreeTuple t := by
  classical
  subst n
  exact ⟨s ∘ (Fintype.equivFin I).symm, h.reindex (Fintype.equivFin I).symm⟩

end HolomorphicModule

end ComplexGeometry
