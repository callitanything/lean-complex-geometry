module

import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalGrowth
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch

/-!
# Canonical degrees of arbitrary effective divisors and exceptional components
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle
open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hk : kodairaDimension E M ≠ ⊥)
  {S : Set M} {s : L.sections}

include hk

/-- A negative canonical degree forces negative self-intersection even
if the chosen pluricanonical divisor contains the curve. -/
theorem exists_exceptional_of_negative_canonical (hr : L.IsReducedSection s S)
    (hi : IsIrreducibleAnalyticSubset E S)
    (h : (canonicalLine E M).intersectionNumber d L < 0) :
    ∃ i : RiemannSphere → M, IsExceptionalCurveOfFirstKind E i ∧ range i = S := by
  refine hr.exists_exceptional_of_neg d hi (lt_of_not_ge fun he ↦ ?_) h
  obtain ⟨m, hm, u, hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  have hn := ((hr.isNefOnCurves_iff hi).mpr he).intersection_nonneg (dense_nonzero hu)
  rw [intersectionNumber_comm, intersectionNumber_power_left] at hn
  exact h.not_ge (nonneg_of_mul_nonneg_right hn (by positivity))

/-- BHPV III.2.3. The exceptional curve is an actual component of the
input divisor, whose components can have arbitrary multiplicities. -/
theorem exists_exceptional_component_of_negative_canonical
    (hs : Dense {x | s.val x ≠ 0})
    (h : (canonicalLine E M).intersectionNumber d L < 0) :
    ∃ i : RiemannSphere → M, IsExceptionalCurveOfFirstKind E i ∧ range i ∈ divisorComponents s := by
  let D := IsCompactDivisor.of_dense hs
  let := D.finite.fintype
  by_contra hn
  apply h.not_ge
  rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  rw [IsCompactDivisor.degree_eq_intersectionNumber]
  by_contra! he
  obtain ⟨i, hi, hr⟩ := exists_exceptional_of_negative_canonical d hk
    (D.component j).isReduced_reducedSection j.property.1.1 he
  exact hn ⟨i, hi, hr.symm ▸ j.property⟩

/-- BHPV III.2.4 in the sense of nonnegative intersection with curves. -/
theorem IsMinimalSurface.canonical_isNefOnCurves (hm : IsMinimalSurface E M) :
    (canonicalLine E M).IsNefOnCurves hm.dimension := by
  intro S C hc
  by_contra! h
  obtain ⟨i, hi, _⟩ := exists_exceptional_of_negative_canonical hm.dimension hk
    C.isReduced_reducedSection hc h
  exact hm.no_exceptional i hi

theorem IsMinimalSurface.canonicalSquare_nonneg (hm : IsMinimalSurface E M) :
    0 ≤ canonicalSquare M hm.dimension := by
  obtain ⟨m, hm', u, hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  have hn := (hm.canonical_isNefOnCurves hk).intersection_nonneg (dense_nonzero hu)
  rw [intersectionNumber_power_right] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

theorem IsMinimalSurface.canonicalSquare_eq_zero_of_kodairaDimension_lt_two
    (hm : IsMinimalSurface E M) (hl : kodairaDimension E M < 2) :
    canonicalSquare M hm.dimension = 0 :=
  (canonicalSquare_nonpos_of_kodairaDimension_lt_two hm.dimension hk hl).antisymm
    (hm.canonicalSquare_nonneg hk)

end ComplexGeometry
