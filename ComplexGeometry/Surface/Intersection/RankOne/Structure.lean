module

import ComplexGeometry.Surface.Intersection.Adjoint.Sections
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# Top cohomology of the structure sheaf in the negative rank one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

omit [ConnectedSpace M] in
theorem anticanonical_isNefOnCurves_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    ((canonicalLine E M).power (-1)).IsNefOnCurves d := by
  intro S C hS
  rw [intersectionNumber_power_left,neg_one_mul,neg_nonneg]
  exact (h.2.1 C hS).le

/-- In the numerical rank one case it suffices to test the top
cohomology comparison for the trivial line. -/
theorem subsingleton_holomorphic_two_or_excess_of_rank_one (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    Subsingleton (holomorphicCohomology E M 2) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  let A := (canonicalLine E M).power (-1)
  have hi : (canonicalLine E M).intersectionNumber d A < 0 := by
    rw [intersectionNumber_power_right,neg_one_mul,neg_neg_iff_pos]
    exact h.1
  have ht : 0 ≤ A.intersectionNumber d (trivial E M) := by
    simp [intersectionNumber,(isTrivial_trivial E M).eulerClass_eq_zero]
  by_cases hs : Subsingleton (holomorphicCohomology E M 2)
  · exact Or.inl hs
  right
  let : Nontrivial (holomorphicCohomology E M 2) := not_subsingleton_iff_nontrivial.mp hs
  apply exists_centered_second_excess (L := trivial E M)
  rw [(anticanonical_isNefOnCurves_of_rank_one h).finrank_hom_canonical_zero_of_nonneg hi ht]
  let : FiniteDimensional ℂ (holomorphicCohomology E M 2) :=
    (isCoherent_structureSheaf (E := E) (M := M)).finiteDimensional_cohomology 2
  have hv : 0 < finrank ℂ (holomorphicCohomology E M 2) := Module.finrank_pos
  exact hv.trans_eq (moduleCohomologyEquiv 2 (trivialModuleIso E M)).finrank_eq.symm

end ComplexGeometry
