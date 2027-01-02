module

public import ComplexGeometry.Analysis.MeanValue.LatticePotentials
public import ComplexGeometry.Analysis.MeanValue.CauchyRiemann
import ComplexGeometry.Analysis.MeanValue.DiscDerivative

/-!
# Constant mean differences and the Cauchy-Riemann equation on a torus
-/

@[expose] public noncomputable section

open Function Filter Metric
open scoped Topology ContDiff

namespace ComplexGeometry.LatticePotentials

variable {B : Submodule ℤ ℂ} {r : ℝ} (a : LatticePotentials B (4 * r)) (K : DiscKernel r)

/-- A periodic change preserves all holomorphic differences. -/
def subtractPeriodic (u : ℂ → ℂ) (hu : Continuous u) (hp : ∀ v : B, Periodic u (v : ℂ)) :
    LatticePotentials B (4 * r) where
  localFun x z := a.localFun x z - u z
  cont x := (a.cont x).sub hu
  compat x y v z hx hy := by
    simp only [hp v _, sub_sub_sub_cancel_right]
    exact a.compat x y v z hx hy

theorem difference_subtractPeriodic (u : ℂ → ℂ) (hu : Continuous u)
    (hp : ∀ v : B, Periodic u (v : ℂ)) (z : ℂ) :
    (a.subtractPeriodic u hu hp).difference K z =
      a.difference K z - (u z - K.average u z) := by
  simp only [difference, subtractPeriodic, K.average_sub (a.cont z) hu]
  ring

/-- Local Cauchy-Riemann differences agree on overlaps. -/
def obstruction (z : ℂ) := cauchyRiemann (a.localFun z) z

variable {c : ℂ} (hd : ∀ z, a.difference K z = c)

include hd

theorem local_mean (x z : ℂ) (h : z ∈ ball x (3 * r)) :
    a.localFun x =ᶠ[𝓝 z] fun w ↦ K.average (a.localFun x) w + c := by
  filter_upwards [isOpen_ball.mem_nhds h] with w hw
  exact sub_eq_iff_eq_add'.mp ((a.difference_local K x w hw).symm.trans (hd w))

theorem local_real (x z : ℂ) (h : z ∈ ball x (3 * r)) :
    DifferentiableAt ℝ (a.localFun x) z := by
  apply K.differentiableAt_of_difference (a.cont x) (c := c)
  filter_upwards [isOpen_ball.mem_nhds h] with w hw
  exact (a.difference_local K x w hw).symm.trans (hd w)

theorem obstruction_shift (x z : ℂ) (u : B) (h : z + u ∈ ball x (3 * r)) :
    a.obstruction z = cauchyRiemann (a.localFun x) (z + u) := by
  have hp := K.positive
  have h₁ := a.local_real K hd z z (mem_ball_self (by linarith))
  have h₂ := a.local_real K hd x (z + u) h
  have h₃ : DifferentiableAt ℝ (fun w : ℂ ↦ a.localFun x (w + u)) z :=
    h₂.comp z (differentiableAt_id.add_const _)
  have h₄ := a.compat z x u z (mem_ball_self (by linarith))
    (mem_ball.mpr (by linarith [mem_ball.mp h]))
  have he := (cauchyRiemann_eq_zero_iff (f := fun w ↦ a.localFun x (w + u) - a.localFun z w)
    (h₃.sub h₁)).mpr h₄
  rw [cauchyRiemann_sub h₃ h₁, cauchyRiemann_shift h₂] at he
  exact (sub_eq_zero.mp he).symm

theorem obstruction_local (x z : ℂ) (h : z ∈ ball x (3 * r)) :
    a.obstruction z = cauchyRiemann (K.average (a.localFun x)) z := by
  have he : a.obstruction z = cauchyRiemann (a.localFun x) z := by
    simpa using a.obstruction_shift K hd x z 0 (by simpa using h)
  rw [he, cauchyRiemann_congr (a.local_mean K hd x z h), cauchyRiemann_add_const]

theorem continuous_obstruction : Continuous a.obstruction := by
  rw [continuous_iff_continuousAt]
  intro z
  have hn : 0 < 3 * r := by linarith [K.positive]
  have hc := continuous_cauchyRiemann ((K.smooth_average (a.cont z)).of_le (by simp))
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hn] with w hw
  exact a.obstruction_local K hd z w hw

theorem periodic_obstruction (v : B) : Periodic a.obstruction (v : ℂ) := by
  intro z
  exact (a.obstruction_shift K hd (z + v) z v (mem_ball_self (by linarith [K.positive]))).symm

end ComplexGeometry.LatticePotentials
