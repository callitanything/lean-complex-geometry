module

public import ComplexGeometry.Analysis.Preparation.DiscCauchy
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removing the simple pole under a Cauchy integral
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

variable {f : ℂ → ℂ} {r : ℝ} {c z : ℂ}

theorem discCauchy_sub_const (hr : 0 ≤ r) (hf : ContinuousOn f (sphere c r))
    (hz : z ∉ sphere c r) :
    discCauchy f c r z - discCauchy (fun _ ↦ f z) c r z =
      (2 * π * I)⁻¹ * ∮ w in C(c,r), dslope f z w := by
  have hn : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀
      (fun w hw ↦ sub_ne_zero.mpr (show w ≠ z from fun h ↦ hz (h ▸ hw)))
  have h : CircleIntegrable (fun w ↦ (w - z)⁻¹ • f w) c r := (hn.smul hf).circleIntegrable hr
  have h' : CircleIntegrable (fun w ↦ (w - z)⁻¹ • f z) c r := (hn.smul (continuousOn_const (c := f z))).circleIntegrable hr
  unfold discCauchy
  rw [← mul_sub,← circleIntegral.integral_sub h h']
  apply congrArg ((2 * π * I)⁻¹ * ·)
  apply circleIntegral.integral_congr hr
  intro w hw
  rw [dslope_of_ne _ (show w ≠ z from fun e ↦ hz (e ▸ hw)),slope,vsub_eq_sub,smul_sub]

theorem discCauchy_const_of_notMem (hr : 0 ≤ r) (hz : z ∉ closedBall c r) (a : ℂ) :
    discCauchy (fun _ ↦ a) c r z = 0 := by
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ (w-z)⁻¹ • a) (closedBall c r) :=
    ((differentiableOn_id.sub (differentiableOn_const z)).inv
      (fun w hw ↦ sub_ne_zero.mpr (show w ≠ z from fun h ↦ hz (h ▸ hw)))).smul
        (differentiableOn_const a)
  rw [discCauchy,DiffContOnCl.circleIntegral_eq_zero hr
    (hd.mono closure_ball_subset_closedBall).diffContOnCl,mul_zero]

end ComplexGeometry
