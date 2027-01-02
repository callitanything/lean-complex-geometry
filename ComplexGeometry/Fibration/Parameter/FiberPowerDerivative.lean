module

public import ComplexGeometry.Curve.Map.FiberPowerCharts
import ComplexGeometry.Curve.Trace.DifferentialTraceChart
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The trace summand in a power chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace FiberPowerCharts

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}
variable (A : FiberPowerCharts q b)

/-- Scalar coefficient of a holomorphic differential in the power chart. -/
def coefficient (η : (canonicalLine ℂ D).sections) (i : ↥(q ⁻¹' {b})) : ℂ → ℂ :=
  ((oneFormCoefficients D).symm η.val).coeff (A.chart i)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem analyticAt_coefficient (η : (canonicalLine ℂ D).sections) (i : ↥(q ⁻¹' {b})) :
    AnalyticAt ℂ (A.coefficient η i) 0 := by
  have hh := (oneForm_mem_canonicalLine_iff ((oneFormCoefficients D).symm η.val)).mp
    (by rw [LinearEquiv.apply_symm_apply]; exact η.property) i.val
  rw [← A.center i]
  exact (OneForm.holomorphicAt_iff_of_mem_maximalAtlas (A.compatible i) (A.mem i)).mp hh

variable {i : ↥(q ⁻¹' {b})} {x : D}

omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem hasDerivAt_chart (hx : x ∈ (A.chart i).source) :
    HasDerivAt (chartAt ℂ b ∘ q ∘ (A.chart i).symm)
      ((localMultiplicity q i.val : ℂ) * A.chart i x ^ (localMultiplicity q i.val - 1))
      (A.chart i x) := by
  apply ((hasDerivAt_pow (localMultiplicity q i.val) (A.chart i x)).add_const
    (chartAt ℂ b b)).congr_of_eventuallyEq
  filter_upwards [(A.chart i).open_target.mem_nhds ((A.chart i).map_source hx)] with z hz
  have he := A.power i _ ((A.chart i).map_target hz)
  rw [curveParameter, (A.chart i).right_inv hz] at he
  exact sub_eq_iff_eq_add.mp he

variable (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)

include hq in
theorem derivative_ne_zero_iff (hx : x ∈ (A.chart i).source) :
    modelDifferential ℂ ℂ q x 1 ≠ 0 ↔
      (localMultiplicity q i.val : ℂ) * A.chart i x ^ (localMultiplicity q i.val - 1) ≠ 0 := by
  have he := curve_derivative_change (hq x) (A.compatible i) hx (A.base i x hx) (A.hasDerivAt_chart hx)
  have hs := TauCeti.deriv_symm_trans_ne_zero (A.compatible i) (chart_mem_maximalAtlas x)
    hx (mem_chart_source ℂ x)
  have ht := transition_ne_zero (mem_chart_source ℂ (q x)) (A.base i x hx)
  refine Iff.trans (and_iff_left hs).symm ?_
  rw [← mul_ne_zero_iff, he, mul_ne_zero_iff, and_iff_right ht]

include hq in
theorem regular_of_ne (hx : x ∈ (A.chart i).source) (hn : q x ≠ b) :
    modelDifferential ℂ ℂ q x 1 ≠ 0 := by
  apply (A.derivative_ne_zero_iff hq hx).mpr
  have hz : A.chart i x ≠ 0 := fun he ↦ hn ((curveParameter_eq_zero_iff
    (A.base i x hx)).mp (by rw [A.power i x hx, he, zero_pow (A.pos i).ne']))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (A.pos i).ne') (pow_ne_zero _ hz)

include hq in
theorem trace_summand (hx : x ∈ (A.chart i).source) (η : (canonicalLine ℂ D).sections) :
    transition ℂ (q x) b (q x) * (η.val x / modelDifferential ℂ ℂ q x 1) =
      A.coefficient η i (A.chart i x) /
        ((localMultiplicity q i.val : ℂ) * A.chart i x ^ (localMultiplicity q i.val - 1)) :=
  trace_coefficient_change (hq x) (A.compatible i) hx (A.base i x hx) (A.hasDerivAt_chart hx) η

end FiberPowerCharts

end ComplexGeometry
