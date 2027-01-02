module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.EulerZero
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodTorus
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SquareObstruction
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler

/-!
# The obstruction on a surface with trivial canonical bundle and zero Euler characteristic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The only extra test when the Euler characteristic vanishes lies
in the case of three periods and irregularity two. -/
theorem rank_two_obstruction_of_trivial_canonical
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (ho : canonicalOrder E X = 1) (he : structureEulerChar E X = 0)
    (hn : ¬ IsComplexTorus E X) :
    (∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E X i)) ∨
    finrank ℂ (holomorphicCohomology E X 2) ≠ 1 ∨
    firstBettiNumber X + 1 < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ∨
    (firstBettiNumber X = 3 ∧ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧
      (¬ HasSquareImaginaryComparison E X ∨
       ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
        (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
        (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
        (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
        finrank ℂ (moduleCohomology N 2) = 2)) := by
  by_cases hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)
  case neg =>
    push Not at hv
    exact .inl hv
  right
  by_cases h₂ : finrank ℂ (holomorphicCohomology E X 2) = 1
  case neg => exact .inl h₂
  right
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  have hq : finrank ℂ (holomorphicCohomology E X 1) = 2 := by
    rw [structureEulerChar_three_terms hv,h₂] at he
    omega
  rcases firstBettiNumber_three_or_four_of_irregularity_two (le_of_not_gt h) hq with hb|hb
  · refine ⟨hb,hq,or_iff_not_imp_left.mpr fun hs ↦ ?_⟩
    have H := exists_rank_two_of_square_comparison ha hb hq (not_not.mp hs) (hv 3 le_rfl)
    rw [h₂, Nat.mul_one] at H
    exact H
  · exact (hn (isComplexTorus_of_algebraicDimension_zero_of_full_periods d ha
      (by rw [ho]; exact Nat.one_pos) hq hb.ge)).elim

end ComplexGeometry
