module

import ComplexGeometry.Surface.Intersection.Curve.DegreeOnPair
import ComplexGeometry.Surface.Adjunction.AdjunctionGenus
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# A smooth curve of negative canonical degree on a surface with effective pluricanonical system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ E] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))

omit [T2Space X] in
include hdi in
/-- Adjunction forces a smooth curve of negative canonical degree to
have genus zero and self-intersection minus one. -/
theorem IsSmoothHypersurface.genus_zero_of_canonical_neg [PreconnectedSpace X]
    (C : IsSmoothHypersurface ℂ E (range i))
    {m : ℤ} (hm : 0 < m) {s : ((canonicalLine E X).power m).sections} (hs : s ≠ 0)
    (h : (canonicalLine E X).degreeOnCurve hi < 0) :
    curveGenus B = 0 ∧ C.selfIntersection hi = -1 ∧
      (canonicalLine E X).degreeOnCurve hi = -1 := by
  have hn : C.selfIntersection hi < 0 := by
    by_contra! hn
    have hh := LineCocycle.degreeOnCurve_nonneg_of_intersectionWith_nonneg hi C hn hs
    rw [LineCocycle.degreeOnCurve_power] at hh
    exact (mul_neg_of_pos_of_neg hm h).not_ge hh
  have ha := C.adjunction_genus hi hdi
  omega

end ComplexGeometry
