module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodDimension
import ComplexGeometry.Sheaf.Comparison.Real.PeriodCriterion
import ComplexGeometry.Sheaf.Comparison.Real.PairRepresentatives
import ComplexGeometry.Algebra.LinearMap.CodimensionOne
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The Betti number bound from pairs of holomorphic Čech cocycles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem realPeriodCodimension_le_one_of_imaginary_primitives
    (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) :
    finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) ≤ 1 := by
  apply finrank_quotient_le_one_of_mem_combination
  intro x y
  obtain ⟨U,hu,z,w,hz,hw,hx,hy⟩ := exists_holomorphicCech_pair x y
  rw [← hx,← hy]
  exact (h U hu z w hz hw).exists_mem_realPeriodImage hu hz hw

variable [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [PreconnectedSpace X]

/-- The first Betti number is at most one short of twice the irregularity
if the imaginary comparison can be solved for each pair. -/
theorem twice_irregularity_le_of_imaginary_primitives
    (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 := by
  rw [← firstBettiNumber_add_realPeriodCodimension]
  have hi := realPeriodCodimension_le_one_of_imaginary_primitives h
  exact add_le_add (le_refl _) (by exact_mod_cast hi)

end ComplexGeometry
