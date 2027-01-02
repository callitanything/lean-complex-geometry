module

import ComplexGeometry.Surface.AlgebraicDimension.PluricanonicalExcess
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler

/-!
# The lower estimate with the Euler characteristic of the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hn : ¬ (canonicalLine E M).IsTorsion)

include ha h hn

/-- With the full Euler characteristic the only additional test is in
degrees above two on the structure sheaf. -/
theorem plurigenus_estimate_euler_or_excess :
    (∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * canonicalSquare M d +
        2 * structureEulerChar E M ≤ 2 * (plurigenus E M m : ℤ)) ∨
      (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ q : ℕ, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E M q) := by
  rcases plurigenus_estimate_or_excess ha h hn with he | he
  · by_cases hv : ∀ q, 3 ≤ q → Subsingleton (holomorphicCohomology E M q)
    · left
      rwa [structureEulerChar_three_terms hv]
    right
    right
    push Not at hv
    exact hv
  exact Or.inr (Or.inl he)

end ComplexGeometry.LineCocycle
