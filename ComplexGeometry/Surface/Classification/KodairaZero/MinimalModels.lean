module

import ComplexGeometry.Surface.MinimalModel.CanonicalOrder
import ComplexGeometry.Surface.Classification.KodairaZero.HodgeRecognition
import ComplexGeometry.Surface.MinimalModel.Meromorphic
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.KodairaZero.Classes
import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# Kodaira dimension zero on every minimal model in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 2) (hk : kodairaDimension E X = 0)

include ha hk

theorem kodaira_zero_classes_or_obstruction :
    (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨ IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) :=
  M.minimal.kodaira_zero_classes_or_obstruction
    (M.kodairaDimension_eq.symm.trans hk) (M.algebraicDimension_eq.symm.trans ha)

/-- The first nonempty degree on the given surface recovers the
canonical order on any minimal model. -/
theorem kodaira_zero_period_or_obstruction :
    (firstPluricanonicalDegree E X = canonicalOrder E M.Space ∧
      0 < canonicalOrder E M.Space ∧
      (∀ n : ℕ, plurigenus E X n = if canonicalOrder E M.Space ∣ n then 1 else 0)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  rcases M.kodaira_zero_classes_or_obstruction ha hk with h | h
  · have ht := canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus h
    have he := M.firstPluricanonicalDegree_eq_order ht
    refine .inl ⟨he,ht,fun n ↦ ?_⟩
    rw [plurigenus_of_kodairaDimension_le_zero E X hk.le,he]
  exact .inr h

theorem kodaira_zero_recognition_or_obstruction :
    ((IsK3Surface E M.Space ↔ firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 1) ∧
      (IsEnriquesSurface E M.Space ↔ firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 2) ∧
      (IsBiellipticSurface E M.Space ↔ firstBettiNumber X = 2) ∧
      (IsComplexTorus E M.Space ↔ firstBettiNumber X = 4)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  rcases M.kodaira_zero_classes_or_obstruction ha hk with h | h
  · have ht := canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus h
    left
    rw [M.firstBettiNumber_eq,M.firstPluricanonicalDegree_eq_order ht]
    exact recognition_of_k3_enriques_bielliptic_or_torus M.finrank h
  exact .inr h

theorem kodaira_zero_hodge_recognition_or_obstruction :
    ((IsK3Surface E M.Space ↔ Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E M.Space ↔ Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E M.Space ↔ Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E M.Space ↔ Module.finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  rw [M.finrank_holomorphicCohomology_eq 1,M.plurigenus_eq 1]
  exact M.minimal.kodaira_zero_hodge_recognition_or_obstruction
    (M.kodairaDimension_eq.symm.trans hk) (M.algebraicDimension_eq.symm.trans ha)

end ComplexGeometry.MinimalModel
