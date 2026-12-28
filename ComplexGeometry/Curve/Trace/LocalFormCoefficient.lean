module

public import ComplexGeometry.Curve.Germ.CurveAtlasOrder
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates

/-!
# Coefficients of differentials defined near one point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {y : D} {c : OpenPartialHomeomorph D ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 D)
  (hy : y ∈ c.source)

/-- Use an arbitrary extension of the preferred coefficients away
from the open on which the differential is given. -/
def formChartCoeff (f : D → ℂ) (c : OpenPartialHomeomorph D ℂ) : ℂ → ℂ :=
  ((oneFormCoefficients D).symm f).coeff c

include hc hy

theorem formChartCoeff_apply (f : D → ℂ) :
    formChartCoeff f c (c y) = f y * deriv (chartAt ℂ y ∘ c.symm) (c y) := by
  have h := ((oneFormCoefficients D).symm f).coeff_eq_coeff_mul_deriv
    (chart_mem_maximalAtlas y) hc (mem_chart_source ℂ y) hy
  rw [← oneFormCoefficients_apply, LinearEquiv.apply_symm_apply] at h
  exact h

theorem formChartCoeff_germ (f : D → ℂ) :
    formChartCoeff f c =ᶠ[𝓝 (c y)]
      ((canonicalLine ℂ D).coeff f y ∘ c.symm) * deriv (chartAt ℂ y ∘ c.symm) := by
  have h := (c.continuousAt_symm (c.map_source hy)).tendsto
  rw [c.left_inv hy] at h
  filter_upwards [c.open_target.mem_nhds (c.map_source hy),
    h.eventually ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))] with z hz hz'
  have he := ((oneFormCoefficients D).symm f).coeff_eq_coeff_mul_deriv
    (chart_mem_maximalAtlas y) hc hz' (c.map_target hz)
  rw [c.right_inv hz] at he
  change _ = transition ℂ (c.symm z) y (c.symm z) * f (c.symm z) * _
  rw [transition_curve, mul_comm _ (f (c.symm z))]
  exact he.trans (congrArg (· * deriv (chartAt ℂ y ∘ c.symm) z)
    (formChartCoeff_apply (chart_mem_maximalAtlas y) hz' f))

theorem analyticAt_formChartCoeff {f : D → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((canonicalLine ℂ D).coeff f y) y) :
    AnalyticAt ℂ (formChartCoeff f c) (c y) := by
  rw [analyticAt_congr (formChartCoeff_germ hc hy f)]
  exact (analyticAt_comp_curveChart hc hy hf).mul
    (TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)).deriv

theorem analyticOrderAt_formChartCoeff {f : D → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((canonicalLine ℂ D).coeff f y) y) :
    analyticOrderAt (formChartCoeff f c) (c y) = curveOrderAt ((canonicalLine ℂ D).coeff f y) y := by
  have ha := TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  have hd := TauCeti.deriv_symm_trans_ne_zero hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  rw [analyticOrderAt_congr (formChartCoeff_germ hc hy f),
    analyticOrderAt_mul (analyticAt_comp_curveChart hc hy hf) ha.deriv,
    (ha.deriv.analyticOrderAt_eq_zero.mpr hd), add_zero, analyticOrderAt_comp_curveChart hc hy]

end ComplexGeometry
