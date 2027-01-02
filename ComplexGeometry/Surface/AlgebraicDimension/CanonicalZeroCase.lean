module

import ComplexGeometry.Surface.Intersection.NonnegativeSquare
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalEstimate
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.PluricanonicalExcess

/-!
# The remaining numerical case for the converse canonical curve test
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)

include ha h

/-- The test for the top cohomology of lines suffices to isolate the
remaining case. The sign of the Euler characteristic is not assumed. -/
theorem canonical_zero_case_or_excess (hk : kodairaDimension E M = ⊥) :
    (canonicalSquare M d = 0 ∧ ¬ (canonicalLine E M).IsTorsion ∧
      finrank ℂ (holomorphicCohomology E M 2) = 0 ∧
      1 ≤ finrank ℂ (holomorphicCohomology E M 1)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have hn : ¬ (canonicalLine E M).IsTorsion := by
    intro ht
    have he := kodairaDimension_eq_zero_of_canonical_torsion ht
    rw [he] at hk
    exact WithBot.coe_ne_bot hk
  rcases h.square_nonneg_or_excess ha with h₀ | he
  · rcases lt_or_eq_of_le (show 0 ≤ canonicalSquare M d from h₀) with hp | hz
    · rcases kodairaDimension_two_or_excess_of_canonicalSquare_pos ha h hp with he | he
      · rw [he] at hk
        exact (WithBot.coe_ne_bot hk).elim
      exact Or.inr he
    rcases plurigenus_estimate_or_excess ha h hn with hl | he
    · rcases second_structure_le_plurigenus_one_or_excess (E := E) (M := M) with ht | he
      · have hv := (kodairaDimension_eq_bot_iff E M).mp hk
        rw [hv 1 (by decide)] at ht
        have hb := hl 2 (by decide)
        rw [← hz, mul_zero, hv 2 (by decide)] at hb
        exact Or.inl ⟨hz.symm, hn, by omega, by omega⟩
      exact Or.inr he
    exact Or.inr he
  exact Or.inr he

end ComplexGeometry
