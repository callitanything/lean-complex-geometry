module

import ComplexGeometry.Surface.Classification.KodairaZero.HodgeNumbers
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.KodairaZero.BettiEquality
import ComplexGeometry.Surface.Classification.KodairaZero.Classes
import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
import ComplexGeometry.Torus.FirstBetti

/-!
# Numerical recognition in Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X)
  (hb : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞))

include d h hb in
theorem hodge_recognition_of_k3_enriques_bielliptic_or_torus :
    (IsK3Surface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1) := by
  obtain ⟨rK,rE,rB,rT⟩ := recognition_of_k3_enriques_bielliptic_or_torus d h
  rw [rK,rE,rB,rT]
  rcases hodge_cases_of_k3_enriques_bielliptic_or_torus d h hb with
    ⟨a,hq,hp⟩ | ⟨a,hq,hp⟩ | ⟨a,hq,hp⟩ | ⟨a,hq,hp⟩
  · norm_num [a.firstBettiNumber_eq_zero,a.2.1,hq,hp]
  · norm_num [a.2.1,a.2.2,hq,hp]
  · norm_num [a.2.1,hq,hp]
  norm_num [a.firstBettiNumber_surface d,hq,hp]

variable (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

include hm hk ha

theorem IsMinimalSurface.kodaira_zero_hodge_recognition_or_obstruction :
    ((IsK3Surface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  rcases hm.kodaira_zero_classes_or_obstruction hk ha with h | ho
  · rcases firstBetti_eq_twice_irregularity_or_obstruction hm.dimension ha with hb | he
    · exact .inl (hodge_recognition_of_k3_enriques_bielliptic_or_torus hm.dimension h hb)
    exact .inr (.inl he)
  exact .inr ho

end ComplexGeometry
