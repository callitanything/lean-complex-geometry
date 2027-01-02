module

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import ComplexGeometry.Analysis.Preparation.DiscCauchy

/-!
# The exterior Cauchy integral in reciprocal coordinates
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- Evaluate the Cauchy kernel at the reciprocal of the given coordinate.
This formula also defines the value at infinity. -/
def exteriorCauchy (f : ℂ → ℂ) (r : ℝ) (t : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ w in C(0,r), ((w*t-1)⁻¹ * t) • f w

@[simp]
theorem exteriorCauchy_zero (f : ℂ → ℂ) (r : ℝ) : exteriorCauchy f r 0 = 0 := by
  simp [exteriorCauchy,circleIntegral]

theorem exteriorCauchy_inv (f : ℂ → ℂ) (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    exteriorCauchy f r z⁻¹ = discCauchy f 0 r z := by
  have he (w : ℂ) : (w*z⁻¹-1)⁻¹ * z⁻¹ = (w-z)⁻¹ := by
    rw [show w*z⁻¹-1 = (w-z)*z⁻¹ by rw [sub_mul,mul_inv_cancel₀ hz],
      mul_inv_rev,inv_inv,mul_comm z, mul_assoc,mul_inv_cancel₀ hz,mul_one]
  simp only [exteriorCauchy,discCauchy,he]

theorem analyticAt_exteriorCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {a : E} {t : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ w ∈ sphere (0 : ℂ) r, AnalyticAt ℂ F (a,w))
    (ht : r * ‖t‖ < 1) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ exteriorCauchy (fun w ↦ F (p.1,w)) r p.2) (a,t) := by
  let H := fun q : (E × ℂ) × ℂ ↦ ((q.2*q.1.2-1)⁻¹ * q.1.2) * F (q.1.1,q.2)
  have hH (w) (hw : w ∈ sphere (0 : ℂ) |r|) : AnalyticAt ℂ H ((a,t),w) := by
    rw [abs_of_nonneg hr] at hw
    have hs : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ q.2 * q.1.2 - 1) ((a,t),w) :=
      (analyticAt_snd.mul (analyticAt_snd.comp analyticAt_fst)).sub analyticAt_const
    have hn : w*t - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have ht' : ‖w*t‖ < 1 := by rwa [norm_mul,mem_sphere_zero_iff_norm.mp hw]
      rw [e,norm_one] at ht'
      exact lt_irrefl _ ht'
    exact ((hs.inv hn).mul (analyticAt_snd.comp analyticAt_fst)).mul
      ((hf w hw).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl)
  exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hH)

end ComplexGeometry
