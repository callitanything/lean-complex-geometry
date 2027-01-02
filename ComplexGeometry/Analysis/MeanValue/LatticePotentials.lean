module

import ComplexGeometry.Analysis.MeanValue.DiscDerivative
public import Mathlib.Algebra.Module.ZLattice.Basic
public import ComplexGeometry.Analysis.MeanValue.DiscKernel

/-!
# Local continuous potentials with holomorphic differences on a torus

The potentials are indexed by centers on the universal covering plane.
Only their restrictions to discs of a common radius carry information.
The difference with a radial average is independent of the choice of
potential on smaller discs.
-/

@[expose] public noncomputable section

open Function Metric Filter
open scoped Topology ContDiff

namespace ComplexGeometry

structure LatticePotentials (B : Submodule ℤ ℂ) (R : ℝ) where
  localFun : ℂ → ℂ → ℂ
  cont : ∀ x, Continuous (localFun x)
  compat : ∀ (x y : ℂ) (u : B) (z : ℂ), z ∈ ball x R → z + u ∈ ball y R →
    DifferentiableAt ℂ (fun w ↦ localFun y (w + u) - localFun x w) z

namespace LatticePotentials

variable {B : Submodule ℤ ℂ} {r : ℝ} (a : LatticePotentials B (4 * r)) (K : DiscKernel r)

/-- The global right-hand side for the equation modulo constants. -/
def difference (z : ℂ) := a.localFun z z - K.average (a.localFun z) z

theorem difference_shift (x z : ℂ) (u : B) (h : z + u ∈ ball x (3 * r)) :
    a.difference K z = a.localFun x (z + u) - K.average (a.localFun x) (z + u) := by
  let f := fun w : ℂ ↦ a.localFun x (w + u)
  let g := a.localFun z
  have hf : Continuous f := (a.cont x).comp (continuous_id.add continuous_const)
  have hd : DifferentiableOn ℂ (fun w ↦ f w - g w) (ball z r) := by
    intro w hw
    have h₁ : w ∈ ball z (4 * r) := mem_ball.mpr (by linarith [mem_ball.mp hw, K.positive])
    have h₂ : w + u ∈ ball x (4 * r) := by
      apply mem_ball.mpr
      have ht := dist_triangle (w + (u : ℂ)) (z + u) x
      rw [dist_add_right] at ht
      linarith [mem_ball.mp hw, mem_ball.mp h]
    exact (a.compat z x u w h₁ h₂).differentiableWithinAt
  have hc := K.average_holomorphic (f := fun w ↦ f w - g w) (hf.sub (a.cont z)) hd
  rw [K.average_sub hf (a.cont z)] at hc
  dsimp only [f, g] at hc
  rw [K.average_shift] at hc
  unfold difference
  linear_combination hc

theorem difference_local (x z : ℂ) (h : z ∈ ball x (3 * r)) :
    a.difference K z = a.localFun x z - K.average (a.localFun x) z := by
  simpa using a.difference_shift K x z 0 (by simpa using h)

theorem continuous_difference : Continuous (a.difference K) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine ((a.cont z).continuousAt.sub
    (K.smooth_average (a.cont z)).continuous.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z (show 0 < 3 * r by linarith [K.positive])] with w hw
  exact a.difference_local K z w hw

theorem periodic_difference (u : B) : Periodic (a.difference K) (u : ℂ) := by
  intro z
  have h : z + u ∈ ball (z + u) (3 * r) := mem_ball_self (by linarith [K.positive])
  exact (a.difference_shift K (z + u) z u h).symm

end LatticePotentials

end ComplexGeometry
