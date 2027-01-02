module

import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.MemberEstimate
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves

/-!
# Many sections from the Riemann–Roch term and a curve test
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)

include h hk

theorem IsNefOnCurves.finrank_hom_canonical_zero_of_nonneg
    (hl : 0 ≤ H.intersectionNumber d L) :
    finrank ℂ (L.homLine (canonicalLine E M)).sections = 0 := by
  apply h.finrank_zero_of_neg
  rw [intersectionNumber_homLine_right, intersectionNumber_comm d H (canonicalLine E M)]
  exact sub_neg.mpr (hk.trans_le hl)

include ha in
theorem IsNefOnCurves.many_sections_or_excess (hl : 0 ≤ H.intersectionNumber d L)
    (t : ℕ) (ht : (2 * ((t : ℤ) + finrank ℂ (holomorphicCohomology E M 1))) <
      L.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L) :
    t < finrank ℂ L.sections ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : t < finrank ℂ L.sections
  · exact Or.inl he
  right
  apply exists_centered_second_excess (L := L)
  rw [h.finrank_hom_canonical_zero_of_nonneg hk hl]
  have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha L
  omega

end ComplexGeometry.LineCocycle
