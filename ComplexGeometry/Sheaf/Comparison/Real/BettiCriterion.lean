module

import ComplexGeometry.Sheaf.Comparison.Real.CechCodimension
import ComplexGeometry.Algebra.LinearMap.QuotientPair
import ComplexGeometry.Sheaf.Comparison.Real.PairCriterion
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Comparison.Real.PeriodDimension

/-!
# A Čech criterion for the first Betti number bound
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

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

/-- The imaginary primitive condition asks exactly for codimension
at most one of the real periods in holomorphic cohomology. -/
theorem twice_irregularity_le_iff_imaginary_primitives :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 ↔
    ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w := by
  refine ⟨?_,twice_irregularity_le_of_imaginary_primitives⟩
  intro hb U hu z w hz hw
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  have h : finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) ≤ 1 := by
    rw [← firstBettiNumber_add_realPeriodCodimension E X,← finrank_realPeriodImage_one E X] at hb
    have he : finrank ℝ (realPeriodImage E X 1) + finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) ≤
        finrank ℝ (realPeriodImage E X 1) + 1 := by exact_mod_cast hb
    exact Nat.le_of_add_le_add_left he
  apply (hasImaginaryPrimitiveCombination_iff hu hz hw).mpr
  exact exists_mem_combination_of_finrank_quotient_le_one _ h _ _

end ComplexGeometry
