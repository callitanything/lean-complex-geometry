module

import ComplexGeometry.Surface.Fibration.Irregular.GenusOneExclusion
import ComplexGeometry.Surface.Fibration.Irregular.GenusOneBase
import ComplexGeometry.Surface.MinimalModel.CurveCriterion
import ComplexGeometry.Surface.MinimalModel.CanonicalTest
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees

/-!
# The canonical curve test up to two cohomological comparisons
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}

/-- The forward test in algebraic dimension two requires no minimality
hypothesis. Its two numerical alternatives concern periods and top cohomology. -/
theorem kodairaDimension_ne_bot_of_nef_or_obstruction
    (ha : algebraicDimension E X = 2) (h : (canonicalLine E X).IsNefOnCurves d) :
    kodairaDimension E X ≠ ⊥ ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hk : kodairaDimension E X = ⊥
  · right
    rcases exists_genus_one_base_or_obstruction ha h hk with
      ⟨C, t, c, u, hT, hK, hC, hn, p, hp, hs, -, -, hg, hq, -, hz, -⟩ | he
    · exact Or.inr (second_excess_of_genus_one_base ha h hk hp hs hz hq hg)
    exact he
  exact Or.inl hk

/-- Outside the two alternatives this characterizes the canonical curve test
on any compact complex surface, including algebraic dimensions zero and one. -/
theorem canonical_curve_test_or_obstruction (d : finrank ℂ E = 2) :
    ((canonicalLine E X).IsNefOnCurves d ↔
      IsMinimalSurface E X ∧ (algebraicDimension E X ≤ 1 ∨ kodairaDimension E X ≠ ⊥)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ⟨fun h ↦ ⟨isMinimalSurface_of_canonical_isNefOnCurves h,
    ?_⟩, ?_⟩
  · have hx : IsCompactComplexSurface E X :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, d⟩
    rcases hx.algebraicDimension_cases with ha | ha | ha
    · exact Or.inl (ha.le.trans zero_le_one)
    · exact Or.inl ha.le
    exact Or.inr ((kodairaDimension_ne_bot_of_nef_or_obstruction ha h).resolve_right he)
  · rintro ⟨hm, ha | hk⟩
    · exact hm.canonical_isNefOnCurves_of_algebraicDimension_le_one ha
    exact hm.canonical_isNefOnCurves hk

end ComplexGeometry
