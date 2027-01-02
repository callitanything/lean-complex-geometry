module

import ComplexGeometry.Surface.Classification.KodairaZero.RegularSurface
import ComplexGeometry.Surface.Classification.KodairaZero.Bielliptic
import ComplexGeometry.Surface.Classification.KodairaZero.CanonicalOrder
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.KodairaZero.BettiEquality
import ComplexGeometry.Surface.Classification.KodairaZero.FullPeriodTorus
import ComplexGeometry.Surface.Classification.KodairaZero.Irregularity

/-!
# The four classes in algebraic dimension two and Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)
  (ht : 0 < canonicalOrder E X)
  (hb : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞))

include hm hk ha

include ht hb in
theorem IsMinimalSurface.classes_of_torsion_and_full_periods_or_excess :
    (IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hq : finrank ℂ (holomorphicCohomology E X 1) = 0
  · rcases k3_or_enriques_of_irregularity_zero_or_excess hm.dimension ha ht hq with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    exact .inr h
  by_cases hq' : finrank ℂ (holomorphicCohomology E X 1) = 1
  · exact .inl (.inr (.inr (.inl
      (hm.bielliptic_of_full_periods_of_kodairaDimension_zero hk ht hq' (by
        rw [hb,hq']
        norm_num)))))
  have h₂ := (hm.irregularity_of_full_periods_of_kodairaDimension_zero hk rfl hb.ge
    (by omega)).1
  exact .inl (.inr (.inr (.inr (hm.torus_of_full_periods_of_kodairaDimension_zero
    hk ht h₂ (by rw [hb,h₂]; norm_num)))))

/-- Only two comparison failures can obstruct the four geometric cases.
The first one includes a positive class. The second uses an actual
point-indexed line on this surface. -/
theorem IsMinimalSurface.kodaira_zero_classes_or_obstruction :
    (IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  rcases hm.canonicalOrder_pos_of_kodairaDimension_zero_or_obstruction hk ha with ht | he
  · rcases firstBetti_eq_twice_irregularity_or_obstruction hm.dimension ha with hb | ho
    · rcases hm.classes_of_torsion_and_full_periods_or_excess hk ha ht hb with h | ⟨J,hJ⟩
      · exact .inl h
      exact .inr (.inr ⟨J,hJ.ne⟩)
    exact .inr (.inl ho)
  exact .inr he

end ComplexGeometry
