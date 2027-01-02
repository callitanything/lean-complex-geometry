module

import ComplexGeometry.Surface.Normalization.SectionBound
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.Surface.Intersection.MemberEstimate
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Sections from trivial restriction and a three-term Euler estimate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)

include ha hq hf hr hs in
/-- An effective residual line already gives a section. Otherwise the three-term
estimate controls the obstruction to lifting a section from the curve. -/
theorem exists_section_of_trivial_restriction_or_excess
    (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hpos : F.intersectionNumber d (canonicalLine E X) < F.intersectionNumber d (R.homLine J))
    (he : (canonicalLine E X).intersectionNumber d (R.homLine J) ≤
      (R.homLine J).intersectionNumber d (R.homLine J)) :
    (∃ v : J.sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  let A := R.homLine J
  have hd : finrank ℂ (A.homLine (canonicalLine E X)).sections = 0 := by
    apply hf.finrank_zero_of_neg
    rw [intersectionNumber_homLine_right]
    exact sub_neg.mpr hpos
  by_cases h₂ : 0 < finrank ℂ (A.cohomology 2)
  · exact Or.inr (exists_centered_second_excess (hd.trans_lt h₂))
  left
  by_cases h₀ : 0 < finrank ℂ A.sections
  · exact exists_section_of_homLine_of_dense hr.dense_nonzero h₀
  have hh := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha A
  have hb := hr.finrank_pullback_le d Y hs J
  rw [ht.finrank_eq_one] at hb
  have hj : 0 < finrank ℂ J.sections := by
    unfold A at h₀ h₂ hh
    omega
  have := nontrivial_of_finrank_pos hj
  exact exists_ne (0 : J.sections)

end ComplexGeometry.LineCocycle
