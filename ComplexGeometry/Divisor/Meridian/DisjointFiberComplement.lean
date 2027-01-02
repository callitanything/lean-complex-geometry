module

import ComplexGeometry.Divisor.Meridian.DisjointComplementBetti
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Fiber complements computed from reduced equations
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E F X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ParacompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace B] [T1Space B] {p : X → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : Continuous p) {S : Set B} (hs : S.Finite)
  {ι : S → Type*} {L : ∀ i, LineCocycle E X (ι i)} (s : ∀ i, (L i).sections)

include hp hs e

theorem firstBettiNumber_delete_of_equations
    (he : ∀ b : S, IsDefiningSection (s b) (p ⁻¹' {b.val}))
    (ht : ∀ b, ∃ n : ℕ, 0 < n ∧ n • (L b).firstChern = 0)
    (hc : ∀ b : S, IsConnected (p ⁻¹' {b.val})) (hn : (p ⁻¹' Sᶜ).Nonempty) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = firstBettiNumber X + (Nat.card S : ℕ∞) := by
  let : Finite S := hs.to_subtype
  let V : Opens X := ⟨p ⁻¹' Sᶜ,hs.isClosed.isOpen_compl.preimage hp⟩
  have hsep : Pairwise fun b c : S ↦ Disjoint (p ⁻¹' {b.val}) (p ⁻¹' {c.val}) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    exact hbc (Subtype.ext ((show p x = b.val from h₁).symm.trans h₂))
  have hv (x : X) : x ∈ V ↔ ∀ b : S, x ∉ p ⁻¹' {b.val} := by
    refine ⟨fun hx b h ↦ hx ((show p x = b.val from h).symm ▸ b.property),fun h h' ↦ ?_⟩
    exact h ⟨p x,h'⟩ rfl
  exact firstBettiNumber_eq_add_of_disjoint (V := V)
    (S := fun b : S ↦ p ⁻¹' {b.val}) e he hsep ht hv hn hc

end ComplexGeometry
