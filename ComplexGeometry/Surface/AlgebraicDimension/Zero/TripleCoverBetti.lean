module

import ComplexGeometry.Manifold.OneForm.Holomorphic.IrregularityBound
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TripleCover
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneForms
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The real period bound in the cyclic triple cover test
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- This version only asks for a Betti number calculation to detect
a discrepancy in degree one. -/
theorem exists_triple_cover_betti_obstruction
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) (he : structureEulerChar E X ≠ 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (canonicalLine E Y).sections < finrank ℂ (holomorphicCohomology E Y 2) ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞)) := by
  obtain ⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hcard,hcyc,haY,hbY,hqY,e,h⟩ :=
    exists_triple_cover_of_structureEulerChar_ne_zero d ha hb he
  refine ⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hcard,hcyc,haY,hbY,hqY,e,?_⟩
  let : CompactSpace Y := hY.compact
  let : T2Space Y := hY.hausdorff
  let : FiniteDimensional ℂ (holomorphicOneForms E Y) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero haY d
  exact h.imp_right fun hr ↦ hr.imp_right fun hg ↦
    lt_of_not_ge fun hl ↦ hg.not_ge (irregularity_le_oneForms_add_one hl)

end ComplexGeometry
