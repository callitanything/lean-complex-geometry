module

import ComplexGeometry.Surface.Classification.Table.RulingDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
import ComplexGeometry.Surface.Classification.ClassDimensions
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira

/-!
# Algebraic dimensions of the negative and Kodaira dimension zero classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsRationalSurface.algebraicDimension_eq_two_of_cases (h : IsRationalSurface E X)
    (h₀ : algebraicDimension E X = 0 →
      IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) :
    algebraicDimension E X = 2 := by
  have hk := h.kodairaDimension_eq_bot
  have hb := h.firstBettiNumber_eq_zero
  rcases h.1.algebraicDimension_cases with ha | ha | ha
  · rcases h₀ ha with hv | ht | ht
    · exact (zero_ne_one (hb.symm.trans hv.2.2)).elim
    · simp [ht.kodairaDimension_eq_zero] at hk
    · simp [ht.kodairaDimension_eq_zero] at hk
  · exact (zero_ne_one (hb.symm.trans
      (firstBetti_eq_one_of_bot_of_algebraicDimension_one h.1.dimension ha hk))).elim
  exact ha

omit [CompactSpace X] [T2Space X]

theorem IsEnriquesSurface.algebraicDimension_eq_two_of_cases (h : IsEnriquesSurface E X)
    (h₀ : algebraicDimension E X = 0 →
      IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) :
    algebraicDimension E X = 2 := by
  rcases h.1.algebraicDimension_cases with ha | ha | ha
  · rcases h₀ ha with hv | ht | ht
    · exact (zero_ne_one (h.2.1.symm.trans hv.2.2)).elim
    · exact ((by decide : (1 : ℕ) ≠ 2) (ht.2.1.symm.trans h.2.2)).elim
    · have := h.1.hausdorff
      exact ((by decide : (1 : ℕ) ≠ 2) (ht.canonicalOrder_eq_one.symm.trans h.2.2)).elim
  · exact (h.algebraicDimension_ne_one ha).elim
  exact ha

omit [ConnectedSpace X] in
/-- Among the allowed dimensions of a compact surface, even first Betti
number in dimension two excludes that dimension for class VII. -/
theorem IsClassVII.algebraicDimension_cases_of_periods (h : IsClassVII E X)
    (hb : algebraicDimension E X = 2 →
      firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) :
    algebraicDimension E X = 0 ∨ algebraicDimension E X = 1 := by
  rcases h.1.algebraicDimension_cases with ha | ha | ha
  · exact .inl ha
  · exact .inr ha
  have he := (hb ha).symm.trans h.2.2
  have : 2 * finrank ℂ (holomorphicCohomology E X 1) = 1 := by exact_mod_cast he
  omega

theorem IsKodairaSurface.algebraicDimension_eq_one_of_periods (h : IsKodairaSurface E X)
    (hb : algebraicDimension E X = 2 →
      firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) :
    algebraicDimension E X = 1 := by
  have hX : IsCompactComplexSurface E X := h.elim (fun hp ↦ hp.1) (fun hs ↦ hs.1)
  rcases hX.algebraicDimension_cases with ha | ha | ha
  · exact (h.algebraicDimension_pos.ne' ha).elim
  · exact ha
  rcases h with hp | hs
  · have he := (hb ha).symm.trans hp.2.1
    have : 2 * finrank ℂ (holomorphicCohomology E X 1) = 3 := by exact_mod_cast he
    omega
  · have he := (hb ha).symm.trans hs.firstBettiNumber_eq_one
    have : 2 * finrank ℂ (holomorphicCohomology E X 1) = 1 := by exact_mod_cast he
    omega

end ComplexGeometry
