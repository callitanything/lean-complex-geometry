module

public import ComplexGeometry.Curve.Trace.LocalFormCoefficient
public import ComplexGeometry.Curve.Germ.VanishingOrder
import ComplexGeometry.Curve.Germ.CurveAtlasOrder
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The order of a multiplier into the canonical line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {y : D} {c : OpenPartialHomeomorph D ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 D)
  (hy : y ∈ c.source)

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle ℂ D ι} (a : L.Hom (canonicalLine ℂ D))

/-- Write the image of a preferred frame of the source line in
the differential coordinate of a chosen curve chart. -/
def Hom.chartFactor (y : D) (c : OpenPartialHomeomorph D ℂ) : ℂ → ℂ :=
  ((L.homLine (canonicalLine ℂ D)).coeff a.val
    ((L.homLine (canonicalLine ℂ D)).indexAt y) ∘ c.symm) * deriv (chartAt ℂ y ∘ c.symm)

include hc hy

theorem Hom.analyticAt_chartFactor :
    AnalyticAt ℂ (a.chartFactor y c) (c y) :=
  (analyticAt_comp_curveChart hc hy
    ((L.homLine (canonicalLine ℂ D)).mem_sections_iff_at_index.mp a.property y)).mul
      (TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)).deriv

theorem Hom.analyticOrderAt_chartFactor :
    analyticOrderAt (a.chartFactor y c) (c y) =
      (L.homLine (canonicalLine ℂ D)).vanishingOrder a y := by
  have ha := TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  have hd := TauCeti.deriv_symm_trans_ne_zero hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  have hf := (L.homLine (canonicalLine ℂ D)).mem_sections_iff_at_index.mp a.property y
  rw [Hom.chartFactor, analyticOrderAt_mul (analyticAt_comp_curveChart hc hy hf) ha.deriv,
    (ha.deriv.analyticOrderAt_eq_zero.mpr hd), add_zero, analyticOrderAt_comp_curveChart hc hy]
  rfl

theorem Hom.formChartCoeff_mul (v : D → ℂ) :
    formChartCoeff (a.val * v) c =ᶠ[𝓝 (c y)]
      a.chartFactor y c * (L.coeff v (L.indexAt y) ∘ c.symm) := by
  have ht := (c.continuousAt_symm (c.map_source hy)).tendsto
  rw [c.left_inv hy] at ht
  refine (formChartCoeff_germ hc hy _).trans ?_
  filter_upwards [ht.eventually ((L.domain (L.indexAt y)).isOpen.mem_nhds (L.mem_domain y))]
    with z hz
  have hne := L.factor_ne_zero (L.mem_domain (c.symm z)) hz
  simp only [Hom.chartFactor, Pi.mul_apply, Function.comp_apply]
  change _ = (L.homLine (canonicalLine ℂ D)).coeff a.val (L.indexAt y,y) (c.symm z) * _ * _
  rw [L.homLine_coeff]
  simp only [coeff, Pi.mul_apply]
  field_simp

end LineCocycle

end ComplexGeometry
