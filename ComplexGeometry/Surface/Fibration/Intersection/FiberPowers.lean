module

import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.LineBundle.Projection.ProjectionDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Nonnegative intersections and growing spaces of sections of fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)

include hs

omit [CompactSpace B] [ConnectedSpace B] in
omit [T2Space B] in
theorem isNefOnCurves_fiber (d : finrank ℂ E = 2) :
    ((line (point b)).pullback hp).IsNefOnCurves d := by
  intro S C hc
  have D := IsCompactDivisor.of_dense C.isReduced_reducedSection.dense_nonzero
  by_cases hv : S ⊆ {x | (fiberDivisorSection hp b).val x = 0}
  · rw [← D.degree_eq_intersectionNumber]
    exact le_of_eq (D.degree_pullback_of_constant hp b _ d fun x hx ↦
      (fiberDivisorSection_zero_iff hp b x).mp
        (hv ((C.isReduced_reducedSection.eq_zero_iff x).mp hx))).symm
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have hf := dense_fiberDivisorSection hp b ⟨x,hc'⟩
  exact intersectionNumber_nonneg d hf
    ((IsCompactDivisor.of_dense hf).finite_commonZeros_of_irreducible d
      C.isReduced_reducedSection hc hv)

omit [ConnectedSpace M] [Nontrivial B] in
theorem unbounded_sections_fiber (C : ℕ) :
    ∃ n : ℕ, C < finrank ℂ (((line (point b)).pullback hp).power n).sections := by
  let n := C + curveGenus B
  refine ⟨n, ?_⟩
  rw [← pullback_power]
  apply lt_of_lt_of_le _ (((line (point b)).power n).finrank_le_pullback hp hs)
  apply lt_of_lt_of_le _ (((line (point b)).power n).finrank_bounds.1)
  rw [degree_power, (isPointSection b).degree_eq_one, mul_one]
  dsimp only [n]
  omega

end ComplexGeometry.LineCocycle
