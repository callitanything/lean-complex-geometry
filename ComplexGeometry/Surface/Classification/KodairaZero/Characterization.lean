module

import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.KodairaZero.Classes
import ComplexGeometry.Surface.MinimalModel.Torsion

/-!
# The minimality and Kodaira dimension test for the four classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)

include d

/-- This direction applies in every algebraic dimension. -/
theorem minimal_kodaira_zero_of_k3_enriques_bielliptic_or_torus
    (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) :
    IsMinimalSurface E X ∧ kodairaDimension E X = 0 := by
  have ht := canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus h
  exact ⟨isMinimalSurface_of_canonicalOrder_pos d ht,
    kodairaDimension_eq_zero_of_torsion E X ht
      ((mem_trivialDegrees_iff_order_dvd E X _).mpr (dvd_refl _))⟩

include ha in
theorem minimal_kodaira_zero_iff_or_obstruction :
    (IsMinimalSurface E X ∧ kodairaDimension E X = 0 ↔
      IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun hn ↦
    ⟨fun ⟨hm,hk⟩ ↦ ?_,minimal_kodaira_zero_of_k3_enriques_bielliptic_or_torus d⟩
  exact (hm.kodaira_zero_classes_or_obstruction hk ha).resolve_right hn

end ComplexGeometry
