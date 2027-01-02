module

import ComplexGeometry.Surface.Intersection.ZeroMovingSquare
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch

/-!
# A negative component of an effective isotropic system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2} {s : L.sections}

theorem IsCompactDivisor.exists_component_of_negative (D : IsCompactDivisor s)
    (h : H.intersectionNumber d L < 0) :
    ∃ i, H.intersectionNumber d (D.component i).reducedLine < 0 := by
  let := D.finite.fintype
  by_contra! hn
  apply h.not_ge
  rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  rw [IsCompactDivisor.degree_eq_intersectionNumber]
  exact hn i

/-- A component passing the curve test in an effective isotropic divisor
itself has square zero. -/
theorem IsNefOnCurves.isotropic_component (h : L.IsNefOnCurves d)
    (hz : L.intersectionNumber d L = 0) (D : IsCompactDivisor s)
    (i : ↥(divisorComponents s)) (hc : (D.component i).reducedLine.IsNefOnCurves d) :
    let A := (D.component i).reducedLine
    L.intersectionNumber d A = 0 ∧ A.intersectionNumber d A = 0 := by
  have hd := ((D.component i).isReduced_reducedSection.dividesSection_iff (t := s)).mpr
    fun _ hx ↦ IsCompactDivisor.component_zero i hx
  have ho := h.intersection_eq_zero_of_divides D.dense hd hz
  exact ⟨ho,hc.intersection_eq_zero_of_divides D.dense hd ((intersectionNumber_comm d _ L).trans ho)⟩

end ComplexGeometry.LineCocycle
