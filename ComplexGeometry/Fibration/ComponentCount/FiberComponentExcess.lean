module

import ComplexGeometry.Fibration.ComponentCount.FiberComponentCard
import ComplexGeometry.Fibration.ComponentCount.ComponentExcess
public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# Small excess in the number of components of a finite collection of fibers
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
  {S : Set B} (hS : S.Finite)

include hp hpr hs hS

theorem card_le_card_analyticComponents_fibers :
    Nat.card S ≤ Nat.card (analyticComponents E (p ⁻¹' S)) := by
  classical
  rw [card_analyticComponents_fibers hp hpr hs hS, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card S hS]
  simpa using (Finset.sum_le_sum (s := hS.toFinset) (f := fun _ ↦ 1)
    (g := fun b ↦ Nat.card (analyticComponents E (p ⁻¹' {b})))
    (fun b _ ↦ card_analyticComponents_fiber_pos hp hpr hs b))

theorem irreducible_fibers_of_card_le
    (h : Nat.card (analyticComponents E (p ⁻¹' S)) ≤ Nat.card S) :
    ∀ b ∈ S, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  classical
  have h' : (∑ b ∈ hS.toFinset, Nat.card (analyticComponents E (p ⁻¹' {b}))) ≤
      hS.toFinset.card := by
    simpa only [← card_analyticComponents_fibers hp hpr hs hS, ← Set.ncard_eq_toFinset_card S hS,
      ← Nat.card_coe_set_eq] using h
  intro b hb
  apply (card_analyticComponents_fiber_eq_one_iff hp hs b).mp
  exact all_eq_one_of_sum_le_card
    (fun c _ ↦ card_analyticComponents_fiber_pos hp hpr hs c) h' b (hS.mem_toFinset.mpr hb)

theorem two_components_of_card_eq_add_one
    (h : Nat.card (analyticComponents E (p ⁻¹' S)) = Nat.card S + 1) :
    ∃ b ∈ S, Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ∀ c ∈ S, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  classical
  have h' : (∑ b ∈ hS.toFinset, Nat.card (analyticComponents E (p ⁻¹' {b}))) =
      hS.toFinset.card + 1 := by
    simpa only [← card_analyticComponents_fibers hp hpr hs hS, ← Set.ncard_eq_toFinset_card S hS,
      ← Nat.card_coe_set_eq] using h
  obtain ⟨b, hb, hb2, hc⟩ := exists_two_of_sum_eq_card_add_one
    (fun c _ ↦ card_analyticComponents_fiber_pos hp hpr hs c) h'
  refine ⟨b, hS.mem_toFinset.mp hb, hb2, ?_⟩
  intro c hcS hcb
  exact (card_analyticComponents_fiber_eq_one_iff hp hs c).mp
    (hc c (hS.mem_toFinset.mpr hcS) hcb)

end ComplexGeometry
