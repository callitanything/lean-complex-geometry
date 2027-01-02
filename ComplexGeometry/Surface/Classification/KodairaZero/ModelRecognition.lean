module

import ComplexGeometry.Surface.Classification.KodairaZero.SourceTests
import ComplexGeometry.Surface.Classification.KodairaZero.Plurigenera
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.Intersection.Curvature.Periods
import ComplexGeometry.Surface.MinimalModel.Existence
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Recognition on arbitrary minimal models and periodicity of the plurigenera
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle
open scoped ContDiff Manifold
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem MinimalModel.betti_recognition_of_algebraicDimension_two (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
      firstPluricanonicalDegree E X = 1) ∧
    (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
      firstPluricanonicalDegree E X = 2) ∧
    (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2) ∧
    (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4) := by
  rcases M.betti_recognition_of_algebraicDimension_two_or_obstruction ha with h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  exact (hJ ((image_numbers M.finrank M.Space).2.2 M.Space J).symm).elim

theorem MinimalModel.hodge_recognition_of_algebraicDimension_two (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
    (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
    (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
    (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧
      Module.finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1) := by
  rcases M.hodge_recognition_of_algebraicDimension_two_or_obstruction ha with h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  exact (hJ ((image_numbers M.finrank M.Space).2.2 M.Space J).symm).elim

theorem plurigenera_of_kodaira_zero_of_algebraicDimension_two (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) :
    (firstPluricanonicalDegree E X = 1 ∨ firstPluricanonicalDegree E X = 2 ∨
      firstPluricanonicalDegree E X = 3 ∨ firstPluricanonicalDegree E X = 4 ∨
      firstPluricanonicalDegree E X = 6) ∧ plurigenus E X 12 = 1 ∧
      (∀ n : ℕ, plurigenus E X (n + 12) = plurigenus E X n) := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
  rcases M.kodaira_zero_plurigenera_or_obstruction ha hk with h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  exact (hJ ((image_numbers M.finrank M.Space).2.2 M.Space J).symm).elim

end ComplexGeometry
