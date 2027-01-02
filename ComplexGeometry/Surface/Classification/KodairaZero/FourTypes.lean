module

import ComplexGeometry.Surface.Classification.KodairaZero.Order
import ComplexGeometry.Surface.Classification.KodairaZero.Characterization
import ComplexGeometry.Surface.Classification.KodairaZero.HodgeRecognition
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
import ComplexGeometry.Surface.Intersection.Curvature.Periods
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The four types in algebraic dimension two and Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle
open scoped ContDiff Manifold
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem minimal_kodaira_zero_iff_of_algebraicDimension_two (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2) :
    IsMinimalSurface E M ∧ kodairaDimension E M = 0 ↔
      IsK3Surface E M ∨ IsEnriquesSurface E M ∨ IsBiellipticSurface E M ∨ IsComplexTorus E M := by
  rcases minimal_kodaira_zero_iff_or_obstruction d ha with h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  exact (hJ ((image_numbers d M).2.2 M J).symm).elim

theorem IsMinimalSurface.kodaira_zero_recognition_of_algebraicDimension_two (hm : IsMinimalSurface E M) (hk : kodairaDimension E M = 0)
    (ha : algebraicDimension E M = 2) :
    (IsK3Surface E M ↔ firstBettiNumber M = 0 ∧ canonicalOrder E M = 1) ∧
    (IsEnriquesSurface E M ↔ firstBettiNumber M = 0 ∧ canonicalOrder E M = 2) ∧
    (IsBiellipticSurface E M ↔ firstBettiNumber M = 2) ∧
    (IsComplexTorus E M ↔ firstBettiNumber M = 4) :=
  recognition_of_k3_enriques_bielliptic_or_torus hm.dimension
    ((minimal_kodaira_zero_iff_of_algebraicDimension_two hm.dimension ha).mp ⟨hm,hk⟩)

theorem IsMinimalSurface.kodaira_zero_hodge_recognition_of_algebraicDimension_two (hm : IsMinimalSurface E M) (hk : kodairaDimension E M = 0)
    (ha : algebraicDimension E M = 2) :
    (IsK3Surface E M ↔ finrank ℂ (holomorphicCohomology E M 1) = 0 ∧ plurigenus E M 1 = 1) ∧
    (IsEnriquesSurface E M ↔ finrank ℂ (holomorphicCohomology E M 1) = 0 ∧ plurigenus E M 1 = 0) ∧
    (IsBiellipticSurface E M ↔ finrank ℂ (holomorphicCohomology E M 1) = 1 ∧ plurigenus E M 1 = 0) ∧
    (IsComplexTorus E M ↔ finrank ℂ (holomorphicCohomology E M 1) = 2 ∧ plurigenus E M 1 = 1) :=
  hodge_recognition_of_k3_enriques_bielliptic_or_torus hm.dimension
    ((minimal_kodaira_zero_iff_of_algebraicDimension_two hm.dimension ha).mp ⟨hm,hk⟩)
    (firstBetti_eq_twice_irregularity_of_algebraicDimension_two hm.dimension ha)

end ComplexGeometry
