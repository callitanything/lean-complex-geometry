module

public import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The Cauchy transform on a fixed disc with holomorphic parameters
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- The Cauchy transform uses only the values on the bounding circle. -/
def discCauchy (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ w in C(c, r), (w - z)⁻¹ • f w

variable {f g : ℂ → ℂ} {c z : ℂ} {r : ℝ}

theorem discCauchy_congr (hr : 0 ≤ r) (he : EqOn f g (sphere c r)) (z : ℂ) :
    discCauchy f c r z = discCauchy g c r z := by
  unfold discCauchy
  exact congrArg _ (circleIntegral.integral_congr hr fun w hw ↦ congrArg _ (he hw))

theorem discCauchy_eq (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hz : z ∈ ball c r) :
    discCauchy f c r z = f z := by
  rw [discCauchy, hf.differentiableOn.circleIntegral_sub_inv_smul hz, smul_eq_mul,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : E × ℂ → ℂ} {a : E}

/-- No hypothesis on the input away from the circle is needed. -/
theorem analyticAt_discCauchy (hf : ∀ w ∈ sphere c r, AnalyticAt ℂ F (a,w))
    (hz : z ∈ ball c r) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ discCauchy (fun w ↦ F (p.1,w)) c r p.2) (a,z) := by
  let H := fun q : (E × ℂ) × ℂ ↦ (q.2 - q.1.2)⁻¹ * F (q.1.1,q.2)
  have hH (w) (hw : w ∈ sphere c |r|) : AnalyticAt ℂ H ((a,z), w) := by
    rw [abs_of_pos (pos_of_mem_ball hz)] at hw
    have hs : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ q.2 - q.1.2) ((a,z),w) :=
      analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)
    exact (hs.inv (sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hw hz))).mul
      ((hf w hw).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl)
  exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hH)

end ComplexGeometry
