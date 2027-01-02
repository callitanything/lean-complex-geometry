module

import ComplexGeometry.Fibration.ComponentCount.ComponentCard
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# Irreducible components of fibers of a proper holomorphic map to a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [Nontrivial B] {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)

include hp hpr hs

theorem card_analyticComponents_fibers {S : Set B} (hS : S.Finite) :
    Nat.card (analyticComponents E (p ⁻¹' S)) =
      ∑ b ∈ hS.toFinset, Nat.card (analyticComponents E (p ⁻¹' {b})) := by
  classical
  have ha (b : B) : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    obtain ⟨c, hc⟩ := exists_ne b
    obtain ⟨x, hx⟩ := hs c
    exact isAnalyticHypersurface_fiber hp ⟨x, hx ▸ hc⟩
  have hd : S.PairwiseDisjoint (fun b ↦ p ⁻¹' {b}) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    apply hij
    exact (mem_singleton_iff.mp hxi).symm.trans (mem_singleton_iff.mp hxj)
  have he : p ⁻¹' S = ⋃ b ∈ S, p ⁻¹' {b} := by
    ext x
    simp
  rw [he]
  exact card_analyticComponents_biUnion hS (fun b _ ↦ ha b)
    (fun _ _ ↦ hpr.isCompact_preimage isCompact_singleton) hd

theorem card_analyticComponents_fiber_pos (b : B) :
    0 < Nat.card (analyticComponents E (p ⁻¹' {b})) := by
  obtain ⟨c, hc⟩ := exists_ne b
  obtain ⟨x, hx⟩ := hs c
  have ha := isAnalyticHypersurface_fiber hp ⟨x, hx ▸ hc⟩
  obtain ⟨y, hy⟩ := hs b
  exact ha.card_analyticComponents_pos (hpr.isCompact_preimage isCompact_singleton) ⟨y, hy⟩

omit hpr in
theorem card_analyticComponents_fiber_eq_one_iff (b : B) :
    Nat.card (analyticComponents E (p ⁻¹' {b})) = 1 ↔
      IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  obtain ⟨c, hc⟩ := exists_ne b
  obtain ⟨x, hx⟩ := hs c
  have ha := isAnalyticHypersurface_fiber hp ⟨x, hx ▸ hc⟩
  exact ha.card_analyticComponents_eq_one_iff

end ComplexGeometry
