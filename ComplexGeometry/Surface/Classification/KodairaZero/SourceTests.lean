module

import ComplexGeometry.Surface.Classification.KodairaZero.MinimalModels
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
import ComplexGeometry.Surface.Classification.ClassDimensions
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Source invariants recognizing the four targets without a Kodaira dimension assumption
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 2)

omit [CompactSpace X] [ConnectedSpace X] in
theorem not_kodaira_zero_classes_of_ne_zero (hn : kodairaDimension E X ≠ 0) :
    ¬ IsK3Surface E M.Space ∧ ¬ IsEnriquesSurface E M.Space ∧
      ¬ IsBiellipticSurface E M.Space ∧ ¬ IsComplexTorus E M.Space := by
  rw [M.kodairaDimension_eq] at hn
  exact ⟨fun h ↦ hn h.kodairaDimension_eq_zero,fun h ↦ hn h.kodairaDimension_eq_zero,
    fun h ↦ hn h.kodairaDimension_eq_zero,fun h ↦ hn h.kodairaDimension_eq_zero⟩

include ha

theorem betti_recognition_of_algebraicDimension_two_or_obstruction :
    ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 2) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  by_cases hk : kodairaDimension E X = 0
  · simpa only [hk,true_and] using M.kodaira_zero_recognition_or_obstruction ha hk
  obtain ⟨a,b,c,d⟩ := M.not_kodaira_zero_classes_of_ne_zero hk
  exact .inl (by simp [hk,a,b,c,d])

theorem hodge_recognition_of_algebraicDimension_two_or_obstruction :
    ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  by_cases hk : kodairaDimension E X = 0
  · simpa only [hk,true_and] using M.kodaira_zero_hodge_recognition_or_obstruction ha hk
  obtain ⟨a,b,c,d⟩ := M.not_kodaira_zero_classes_of_ne_zero hk
  exact .inl (by simp [hk,a,b,c,d])

end ComplexGeometry.MinimalModel
