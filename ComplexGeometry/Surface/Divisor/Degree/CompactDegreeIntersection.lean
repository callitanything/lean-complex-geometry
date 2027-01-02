module

import ComplexGeometry.Surface.Divisor.Component.ComponentSum
import ComplexGeometry.Surface.Normalization.Genus
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Euler.EulerOperations

/-!
# Agreement of the degree on a compact divisor with the cohomological intersection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

variable [CompactSpace X]

/-- The component formula counts all multiplicities, including shared
components in an improper intersection on a compact surface. -/
theorem degree_eq_intersectionNumber (K : LineCocycle E X κ) :
    D.degree d K = K.intersectionNumber d L := by
  refine D.sum_weight_mul (fun J ↦ K.intersectionNumber d J)
    (fun j ↦ K.degreeOnCurve (D.normalization j d).holomorphic) ?_ ?_
  · intro μ J h
    rw [intersectionNumber,h.eulerClass_eq_zero,map_zero]
  · intro μ J j
    rw [intersectionNumber_homLine_right,
      (D.normalization j d).isNormalization.intersectionNumber_eq_degree d
        (D.component j).isReduced_reducedSection K]
    rfl

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
