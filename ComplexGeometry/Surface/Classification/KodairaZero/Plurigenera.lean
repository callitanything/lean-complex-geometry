module

import ComplexGeometry.Surface.Classification.KodairaZero.MinimalModels
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder

/-!
# The first effective degree and the twelfth plurigenus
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

/-- These are plurigenera of the original surface, even when the
canonical bundle on that surface does not have finite order. -/
theorem kodaira_zero_plurigenera_or_obstruction :
    ((firstPluricanonicalDegree E X = 1 ∨ firstPluricanonicalDegree E X = 2 ∨
      firstPluricanonicalDegree E X = 3 ∨ firstPluricanonicalDegree E X = 4 ∨
      firstPluricanonicalDegree E X = 6) ∧ plurigenus E X 12 = 1 ∧
      (∀ n : ℕ, plurigenus E X (n + 12) = plurigenus E X n)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      Module.finrank ℂ (J.cohomology 2) := by
  rcases M.kodaira_zero_classes_or_obstruction ha hk with h | h
  · left
    have ht := canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus h
    have he := M.firstPluricanonicalDegree_eq_order ht
    have hc : canonicalOrder E M.Space = 1 ∨ canonicalOrder E M.Space = 2 ∨
        canonicalOrder E M.Space = 3 ∨ canonicalOrder E M.Space = 4 ∨
        canonicalOrder E M.Space = 6 := by
      rcases h with a | a | a | a
      · exact .inl a.2.1
      · exact .inr (.inl a.2.2)
      · exact .inr a.canonicalOrder_cases
      exact .inl a.canonicalOrder_eq_one
    have hd : firstPluricanonicalDegree E X ∣ 12 := by
      rw [he]
      rcases hc with h | h | h | h | h <;> rw [h] <;> decide
    refine ⟨by rwa [he],?_,fun n ↦ ?_⟩
    · rw [plurigenus_of_kodairaDimension_le_zero E X hk.le, ite_eq_left hd]
    simp only [plurigenus_of_kodairaDimension_le_zero E X hk.le, Nat.dvd_add_left hd]
  exact .inr h

end ComplexGeometry.MinimalModel
