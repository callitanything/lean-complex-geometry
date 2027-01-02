module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.EffectiveCanonical
import ComplexGeometry.Surface.AlgebraicDimension.Zero.DoubleCoverHigh
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodTorus
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SquareObstruction

/-!
# The tests for a torus at irregularity two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Only the structure sheaf is needed for the higher-degree test on
a double cover. On the given surface the line test concerns morphisms
to the canonical bundle, and the rank two test only occurs when that
bundle is trivial. -/
theorem IsMinimalSurface.torus_or_comparison_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) :
    IsComplexTorus E X ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q)) ∨
    (canonicalOrder E X = 1 ∧ firstBettiNumber X = 3 ∧
     (¬ HasSquareImaginaryComparison E X ∨
      ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
        (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
        (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
        (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
        2 ≤ finrank ℂ (moduleCohomology N 2))) := by
  rcases hm.canonical_trivial_or_higher_obstruction ha hb hχ hg with ht | h | ⟨A,hA,ho,i,hi,hh⟩
  · rw [isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine] at ht
    rcases hb.eq_or_lt with h|h
    · refine .inr (.inr (.inr ⟨ht,h.symm,or_iff_not_imp_left.mpr fun hs ↦ ?_⟩))
      obtain ⟨N,π,hl,hf,hd⟩ :=
        exists_rank_two_of_square_comparison ha h.symm hq (not_not.mp hs) (hv 3 le_rfl)
      rw [structureEulerChar_three_terms hv,hq] at hχ
      exact ⟨N,π,hl,hf,by omega⟩
    · exact .inl (isComplexTorus_of_algebraicDimension_zero_of_full_periods hm.dimension ha
        (by rw [ht]; exact Nat.one_pos) hq (Order.add_one_le_of_lt h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl
      (exists_double_cover_of_high_cohomology hm.dimension ha hA ho hi hh)))

end ComplexGeometry
