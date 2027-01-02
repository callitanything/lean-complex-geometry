module

import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.Normalization.TotalDelta
import ComplexGeometry.Divisor.Reduced.ReducedDivision

/-!
# Genus, adjunction and intersection with a reduced curve on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (hr : L.IsReducedSection s S)
variable [ConnectedSpace B]

include h d hr

theorem arithmeticGenus_eq_curveGenus_add_delta :
    arithmeticGenus s = (curveGenus B : ℤ) + h.totalDelta := by
  let := h.compactSpace
  rw [h.arithmeticGenus_eq d hr,structureEulerChar_curve]
  ring

theorem curveGenus_le_arithmeticGenus :
    (curveGenus B : ℤ) ≤ arithmeticGenus s := by
  rw [h.arithmeticGenus_eq_curveGenus_add_delta d hr]
  exact le_add_of_nonneg_right h.totalDelta_nonneg

theorem arithmeticGenus_eq_curveGenus_iff :
    arithmeticGenus s = (curveGenus B : ℤ) ↔ IsSmoothHypersurface ℂ E S := by
  rw [h.arithmeticGenus_eq_curveGenus_add_delta d hr,add_eq_left,
    h.totalDelta_eq_zero_iff d hr.isAnalyticHypersurface]

theorem arithmeticGenus_eq_zero_iff :
    arithmeticGenus s = 0 ↔ curveGenus B = 0 ∧ IsSmoothHypersurface ℂ E S := by
  rw [h.arithmeticGenus_eq_curveGenus_add_delta d hr,
    ← h.totalDelta_eq_zero_iff d hr.isAnalyticHypersurface]
  have := h.totalDelta_nonneg
  omega

theorem intersectionNumber_eq_degree [CompactSpace B] (K : LineCocycle E X κ) :
    intersectionNumber d K L = (K.pullback h.holomorphic).degree := by
  have he := h.moduleEulerChar_divisorModule d hr K
  rw [moduleEulerChar_divisorModule_eq_intersection d K hr.dense_nonzero,
    h.arithmeticGenus_eq_curveGenus_add_delta d hr,holomorphicEulerChar_curve] at he
  omega

theorem adjunction_genus :
    2 * (curveGenus B : ℤ) - 2 =
      intersectionNumber d (canonicalLine E X) L + intersectionNumber d L L -
        2 * h.totalDelta := by
  have he := arithmeticGenus_adjunction d hr.dense_nonzero
  rw [h.arithmeticGenus_eq_curveGenus_add_delta d hr] at he
  omega

end IsCurveNormalization

end ComplexGeometry
