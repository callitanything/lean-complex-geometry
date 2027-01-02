module

public import ComplexGeometry.Analysis.MeanValue.MeanObstruction
import ComplexGeometry.Analysis.MeanValue.DiscDerivative
import ComplexGeometry.Analysis.MeanValue.DiscMaximum

/-!
# Local solutions of the Cauchy-Riemann equation modulo a single real-linear term
-/

public section

open Function Filter Metric
open scoped Topology ContDiff

namespace ComplexGeometry.LatticePotentials

variable {B : Submodule ℤ ℂ} {r : ℝ} (a : LatticePotentials B (4 * r)) (K : DiscKernel r)
  {c : ℂ} (hd : ∀ z, a.difference K z = c)

include hd

theorem average_obstruction (z : ℂ) : K.average a.obstruction z = a.obstruction z := by
  have hr := K.positive
  let F := K.average (a.localFun z)
  have he : K.average F =ᶠ[𝓝 z] fun w ↦ F w - c := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hl : Set.EqOn F (fun t ↦ a.localFun z t - c) (ball w r) := by
      intro t ht
      have hm : t ∈ ball z (3 * r) :=
        mem_ball.mpr (by linarith [dist_triangle t w z, mem_ball.mp ht, mem_ball.mp hw])
      have h := (a.difference_local K z t hm).symm.trans (hd t)
      exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp h).symm
    rw [K.average_congr hl, K.average_sub (a.cont z) continuous_const, K.average_const]
  have ho : Set.EqOn a.obstruction (cauchyRiemann F) (ball z r) :=
    fun w hw ↦ a.obstruction_local K hd z w (mem_ball.mpr (by linarith [mem_ball.mp hw]))
  have hF : ContDiff ℝ 1 F := (K.smooth_average (a.cont z)).of_le (by simp)
  rw [K.average_congr ho, ← K.cauchyRiemann_average hF, cauchyRiemann_congr he,
    ho (mem_ball_self hr)]
  simp only [cauchyRiemann, fderiv_sub_const]

variable [DiscreteTopology B] [IsZLattice ℝ B]

theorem obstruction_eq_constant (z : ℂ) : a.obstruction z = a.obstruction 0 := by
  have hf := a.continuous_obstruction K hd
  have hK := IsZLattice.isCompact_range_of_periodic B _ hf
    (fun w u hu ↦ a.periodic_obstruction K hd ⟨u, hu⟩ w)
  exact K.constant_of_compact_range hf hK (c := 0)
    (fun w ↦ sub_eq_zero.mpr (a.average_obstruction K hd w).symm) z

theorem differentiable_sub_linear (x z : ℂ) (h : z ∈ ball x (3 * r)) :
    DifferentiableAt ℂ (fun w ↦ a.localFun x w - imaginaryCorrection (a.obstruction 0) w) z := by
  refine differentiableAt_sub_correction (a.local_real K hd x z h) ?_
  have he : a.obstruction z = cauchyRiemann (a.localFun x) z := by
    simpa using a.obstruction_shift K hd x z 0 (by simpa using h)
  exact he.symm.trans (a.obstruction_eq_constant K hd z)

end ComplexGeometry.LatticePotentials
