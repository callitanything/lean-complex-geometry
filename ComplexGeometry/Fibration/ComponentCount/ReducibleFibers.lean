module

import ComplexGeometry.Fibration.ComponentCount.FiberComponentExcess
import ComplexGeometry.Fibration.RegularFiber.RegularFiberIrreducible
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.Fibration.ComponentCount.FiberComponentCard

/-!
# When the component count singles out the reducible fibers
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [PreconnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) {S : Set B} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : B} (ha : a ∉ S) (hc : IsConnected (p ⁻¹' {a}))

include hp hpr hs hd ha hc

/-- The support of every fiber is irreducible, including the omitted ones. -/
theorem irreducible_all_fibers_of_card_le
    (h : Nat.card (analyticComponents E (p ⁻¹' S)) ≤ Nat.card S) :
    ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  have hreg : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    simpa [hx] using ha
  have hsurj := surjective_of_nonempty_regularFiber hp hpr hreg hc.nonempty
  intro b
  by_cases hb : b ∈ S
  · exact irreducible_fibers_of_card_le hp hpr hsurj hs h b hb
  · have hbreg : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
      intro x hx
      apply hd x
      simpa [hx] using hb
    exact isIrreducibleAnalyticSubset_of_regularFiber hp hbreg hsurj
      (isConnected_of_regularFibers hp hpr hreg hc b hbreg)

/-- A single fiber has two components. Every other fiber has irreducible support. -/
theorem unique_reducible_fiber_of_card_eq_add_one
    (h : Nat.card (analyticComponents E (p ⁻¹' S)) = Nat.card S + 1) :
    ∃ b ∈ S, Nat.card (analyticComponents E (p ⁻¹' {b})) = 2 ∧
      ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) ∧
      ∀ c, c ≠ b → IsIrreducibleAnalyticSubset E (p ⁻¹' {c}) := by
  have hreg : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    simpa [hx] using ha
  have hsurj := surjective_of_nonempty_regularFiber hp hpr hreg hc.nonempty
  obtain ⟨b, hb, hb2, hothers⟩ := two_components_of_card_eq_add_one hp hpr hsurj hs h
  refine ⟨b, hb, hb2, ?_, ?_⟩
  · intro hirr
    have heq := (card_analyticComponents_fiber_eq_one_iff hp hsurj b).mpr hirr
    omega
  · intro c hcb
    by_cases hcS : c ∈ S
    · exact hothers c hcS hcb
    · have hcreg : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
        intro x hx
        apply hd x
        simpa [hx] using hcS
      exact isIrreducibleAnalyticSubset_of_regularFiber hp hcreg hsurj
        (isConnected_of_regularFibers hp hpr hreg hc c hcreg)

end ComplexGeometry
