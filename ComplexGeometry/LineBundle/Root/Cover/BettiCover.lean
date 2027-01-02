module

public import ComplexGeometry.LineBundle.Root.Cover.Euler
public import ComplexGeometry.LineBundle.Root.Component.Degree
public import ComplexGeometry.LineBundle.Exponential.TorsionBetti
public import ComplexGeometry.Topology.Covering.Deck.DeckAction
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Root.RootCover

/-!
# Connected cyclic coverings with prescribed degree and holomorphic Euler characteristic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M] [ConnectedSpace (L.Root s hn hs)]

/-- The action of roots of unity exhausts the deck group. -/
def deckEquiv : rootsOfUnity n ℂ ≃* deck (base (s := s) (hn := hn) (hs := hs)) :=
  MulEquiv.ofBijective (toDeck base_smul) (bijective_toDeck isCoveringMap_base base_smul
    (fun _ _ ↦ existsUnique_smul))

end LineCocycle.Root

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

variable (E) in
/-- Positive first Betti number gives covers with multiplicative Euler
characteristic in every positive degree. -/
theorem exists_cyclic_cover_euler_of_firstBettiNumber_pos
    (hb : 0 < firstBettiNumber X) {n : ℕ} (hn : 0 < n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      CompactSpace Y ∧ T2Space Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = n) ∧ IsCyclic (deck p) ∧
      Nonempty (rootsOfUnity n ℂ ≃* deck p) ∧
      structureEulerChar E Y = n * structureEulerChar E X := by
  obtain ⟨L,hL,ho⟩ := LineCocycle.exists_firstChern_eq_zero_orderOf E hb hn
  obtain ⟨s,hs⟩ := (L.isTrivial_natPower_iff n).mpr (dvd_of_eq ho)
  let : NeZero n := ⟨hn.ne'⟩
  let : ConnectedSpace (L.Root s hn hs) := LineCocycle.Root.connectedSpace_of_orderOf ho.symm
  let e := LineCocycle.Root.deckEquiv (s := s) (hn := hn) (hs := hs)
  exact ⟨L.Root s hn hs,_,_,inferInstance,inferInstance,LineCocycle.Root.base,
    inferInstance,inferInstance,LineCocycle.Root.isCoveringMap_base,
    LineCocycle.Root.surjective_base,LineCocycle.Root.isLocalDiffeomorph_base,
    LineCocycle.Root.card_fiber,isCyclic_of_surjective e e.surjective,⟨e⟩,
    LineCocycle.Root.structureEulerChar_eq_mul hL⟩

end ComplexGeometry
