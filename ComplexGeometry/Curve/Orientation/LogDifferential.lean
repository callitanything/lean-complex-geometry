module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Curve.Residue.Trace.Disc
public import ComplexGeometry.Topology.Winding.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.RealForm
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem

/-!
# The logarithmic differential of a coordinate

In the preferred chart at a point `p`, with coordinate `z` centered at `p`, we use the
form `dz / (2πi z)`. It is holomorphic away from `p` and has residue `(2πi)⁻¹`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Metric Set TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace ComplexGeometry.CurveOrientation

open ANNS.LineClass TauCeti TauCeti.RiemannSurface

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] (p : B)

/-- The form `dz / (2πi z)` in the preferred chart at `p`. Its values at `p` and outside
the domain of the chart are not used. -/
def logDifferential : OneForm B := fun x ↦
  (period * curveParameter p x)⁻¹ • mvfderiv 𝓘(ℂ) (chartAt ℂ p) x

theorem coeff_logDifferential {z : ℂ} (hz : z ∈ (chartAt ℂ p).target) :
    (logDifferential p).coeff (chartAt ℂ p) z = (period * (z - chartAt ℂ p p))⁻¹ := by
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hx := (chartAt ℂ p).map_target hz
  have h := (OneForm.coeff_eq_iff (logDifferential p) (chart_mem_maximalAtlas (I := 𝓘(ℂ)) p) hx
    (c := (period * curveParameter p ((chartAt ℂ p).symm z))⁻¹)).mpr rfl
  rw [(chartAt ℂ p).right_inv hz] at h
  rw [h, curveParameter, (chartAt ℂ p).right_inv hz]

theorem holomorphicAt_logDifferential {x : B} (hx : x ∈ (chartAt ℂ p).source) (hp : x ≠ p) :
    (logDifferential p).HolomorphicAt x := by
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hz := (chartAt ℂ p).map_source hx
  have hne : chartAt ℂ p x - chartAt ℂ p p ≠ 0 := fun h ↦
    hp ((chartAt ℂ p).injOn hx (mem_chart_source ℂ p) (sub_eq_zero.mp h))
  have h : (logDifferential p).HolomorphicAt ((chartAt ℂ p).symm (chartAt ℂ p x)) :=
    (OneForm.holomorphicAt_symm_iff_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) p) hz).mpr
      (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).inv
        (mul_ne_zero period_ne hne)).congr (by
          filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with w hw
          exact (coeff_logDifferential p hw).symm))
  rwa [(chartAt ℂ p).left_inv hx] at h

theorem residue_logDifferential : (logDifferential p).residue p = period⁻¹ := by
  rw [OneForm.residue_def, Contour.residue_congr_nhdsNE (g := fun z ↦
    period⁻¹ * (z - chartAt ℂ p p)⁻¹)]
  · exact Contour.residue_const_mul_sub_inv _ _
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with z hz
    rw [coeff_logDifferential p hz, mul_inv]

end ComplexGeometry.CurveOrientation
