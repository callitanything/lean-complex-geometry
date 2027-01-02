module

import ComplexGeometry.Surface.AlgebraicDimension.CanonicalGrowth
import ComplexGeometry.Surface.AlgebraicDimension.QuadraticGrowth
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.LineBundle.Tensor.PowerHomDimension
import ComplexGeometry.Surface.AlgebraicDimension.PluricanonicalExcess
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# The positive-square case of the canonical estimate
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

omit [ConnectedSpace M] [CompactSpace M] [T2Space M] in
theorem second_structure_le_plurigenus_one_or_excess :
    finrank ℂ (holomorphicCohomology E M 2) ≤ plurigenus E M 1 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : finrank ℂ (holomorphicCohomology E M 2) ≤ plurigenus E M 1
  · exact Or.inl he
  right
  apply exists_centered_second_excess (L := (canonicalLine E M).power 0)
  rw [finrank_homLine_power_self, sub_zero, canonicalLine_sections,
    (moduleCohomologyEquiv 2 (canonicalLine E M).powerZeroIso.moduleIso).finrank_eq,
    (moduleCohomologyEquiv 2 (trivialModuleIso E M)).finrank_eq]
  exact lt_of_not_ge he

theorem kodairaDimension_eq_zero_of_canonical_torsion
    (ht : (canonicalLine E M).IsTorsion) : kodairaDimension E M = 0 := by
  obtain ⟨m,hm,hT⟩ := ht
  exact kodairaDimension_eq_zero_of_torsion E M hm
    ((isTrivial_canonicalLine_power_iff E M _).mp hT)

include ha h in
theorem kodairaDimension_two_or_excess_of_canonicalSquare_pos
    (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hn : (canonicalLine E M).IsTorsion
  · left
    apply kodairaDimension_eq_two_of_canonicalSquare_pos d _ hp
    rw [kodairaDimension_eq_zero_of_canonical_torsion hn]
    exact WithBot.coe_ne_bot
  rcases plurigenus_estimate_or_excess ha h hn with he | he
  · have hS : IsCompactComplexSurface E M :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, d⟩
    exact Or.inl (hS.kodairaDimension_eq_two_of_plurigenus_estimate hp he)
  exact Or.inr he

end ComplexGeometry
