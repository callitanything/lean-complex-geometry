module

import ComplexGeometry.LineBundle.Root.Cover.CharacterSummand
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Root.Component.Degree
import ComplexGeometry.LineBundle.Root.Cover.BettiCover
import ComplexGeometry.LineBundle.Root.Cover.Euler
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
import ComplexGeometry.Surface.Kodaira.Secondary.CoverBettiExclusions

/-!
# Detecting high cohomology of a two-torsion line on a connected double cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The cover comes from the given line, whose order ensures
connectedness. The vanishing first Chern class gives the formula for
the Euler characteristic. -/
theorem exists_double_cover_of_high_cohomology
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    {ι : Type} {A : LineCocycle E X ι} (hA : A.firstChern = 0) (ho : orderOf A.picardClass = 2)
    {q : ℕ} (hq : 3 ≤ q) (h : Nontrivial (A.cohomology q)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q) := by
  obtain ⟨s,hs⟩ := (A.isTrivial_natPower_iff 2).mpr (dvd_of_eq ho)
  have hn : 0 < 2 := by decide
  let : ConnectedSpace (A.Root s hn hs) := Root.connectedSpace_of_orderOf ho.symm
  let e := Root.deckEquiv (s := s) (hn := hn) (hs := hs)
  have hp := Root.isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)
  exact ⟨A.Root s hn hs,_,_,inferInstance,inferInstance,Root.base,
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,
    Root.isCoveringMap_base,Root.surjective_base,hp,Root.card_fiber,
    isCyclic_of_surjective e e.surjective,
    (algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha,
    firstBettiNumber_le_of_compact_localDiffeomorph hp,
    by simpa only [Nat.cast_ofNat] using
      (Root.structureEulerChar_eq_mul (s := s) (hn := hn) (hs := hs) hA),
    q,hq,Root.nontrivial_of_line_cohomology s hn hs q h⟩

end ComplexGeometry
