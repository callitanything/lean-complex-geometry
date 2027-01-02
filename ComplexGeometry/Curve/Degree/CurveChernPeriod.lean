module

public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import ComplexGeometry.Topology.Orientation.Curve.CurveFundamentalClass
import ComplexGeometry.Curve.Chern.PointChernEvaluation
import ComplexGeometry.LineBundle.Chern.Comparison

/-!
# The image of a parametrized compact curve in integral homology
-/

@[expose] public noncomputable section

open Function Set TauCeti Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [ParacompactSpace M]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)


section CurveClass

omit [T2Space M] [ParacompactSpace M] in
/-- The image of the fundamental class of the curve. -/
def curveClass : IntegralHomology M 2 :=
  IntegralHomology.map (⟨i, hi.continuous⟩ : C(B,M)) 2 (curveFundamentalClass B)

end CurveClass

namespace LineCocycle

variable (L : LineCocycle E M ι)

theorem chernPeriods_curveClass :
    L.chernPeriods (curveClass hi) = L.degreeOnCurve hi :=
  (L.eval_firstChern_pullback hi (curveFundamentalClass B)).symm.trans
    (L.pullback hi).chernPeriods_curveFundamentalClass

theorem degreeOnCurve_eq_zero_of_rationalFirstChern_eq_zero (h : L.rationalFirstChern = 0) :
    L.degreeOnCurve hi = 0 := by
  rw [← L.chernPeriods_curveClass hi, L.admitsFlatPresentation_iff_chernPeriods.mp
    (L.rationalFirstChern_eq_zero_iff.mp h)]
  rfl

theorem degreeOnCurve_eq_zero_of_bettiNumber_eq_zero (h : bettiNumber M 2 = 0) :
    L.degreeOnCurve hi = 0 :=
  L.degreeOnCurve_eq_zero_of_rationalFirstChern_eq_zero hi
    (L.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h)

theorem degreeOnCurve_eq_zero_of_torsion (h : ∃ k : ℤ, k ≠ 0 ∧ k • curveClass hi = 0) :
    L.degreeOnCurve hi = 0 := by
  rw [← L.chernPeriods_curveClass hi]
  obtain ⟨k, hk, hc⟩ := h
  have ht := congrArg L.chernPeriods hc
  rw [map_zsmul, map_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left hk

end LineCocycle

end ComplexGeometry
