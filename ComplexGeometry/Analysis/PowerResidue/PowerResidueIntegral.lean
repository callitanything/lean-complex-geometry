module

public import ComplexGeometry.Analysis.PowerResidue.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic continuation of the sum across the branch value
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

open Complex Real

variable {m : ℕ} {t : ℂ} {r : ℝ} {F : ℂ → ℂ}

theorem powerResidue_eq_circleIntegral (hm : 0 < m) (hr : 0 < r) (ht : ‖t‖ < r ^ m)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    powerResidue m F t = (2 * π * I)⁻¹ * ∮ z in C(0, r), F z / (z ^ m - t) := by
  by_cases ht0 : t = 0
  · subst t
    have hi := hF.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr (m - 1)
    simp only [smul_eq_mul, sub_zero, Nat.sub_add_cancel hm, one_div, inv_mul_eq_div] at hi
    rw [powerResidue_zero]
    simp only [sub_zero]
    rw [hi]
    field_simp [two_pi_I_ne_zero]
  have he : EqOn
      (fun z ↦ logDeriv (fun w : ℂ ↦ w ^ m - t) z * (z * F z / (m : ℂ)))
      (fun z ↦ F z + t * (F z / (z ^ m - t))) (sphere 0 r) := by
    intro z hz
    have hd : z ^ m - t ≠ 0 := (isWeierstrassDisc_pow_sub hm hr ht).boundary _ hz
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hpow : z ^ (m - 1) * z = z ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    dsimp only
    rw [logDeriv_apply, ((hasDerivAt_pow m z).sub_const t).deriv]
    field_simp
    linear_combination F z * hpow
  have hzero : (∮ z in C(0, r), F z) = 0 :=
    (hF.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
      hr.le
  have hfc := hF.continuousOn.mono sphere_subset_closedBall
  have hgc : ContinuousOn (fun z ↦ t * (F z / (z ^ m - t))) (sphere 0 r) :=
    continuousOn_const.mul (hfc.div ((continuousOn_id.pow m).sub continuousOn_const)
      (isWeierstrassDisc_pow_sub hm hr ht).boundary)
  apply mul_left_cancel₀ ht0
  rw [← discTrace_pow_sub hm hr ht hF, discTrace, circleIntegral.integral_congr hr.le he,
    circleIntegral.integral_add (hfc.circleIntegrable hr.le) (hgc.circleIntegrable hr.le),
    circleIntegral.integral_const_mul, hzero, zero_add, mul_left_comm]

theorem analyticOnNhd_powerResidue (hm : 0 < m) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    AnalyticOnNhd ℂ (powerResidue m F) (ball 0 (r ^ m)) := by
  intro t ht
  have hh : ∀ z ∈ sphere (0 : ℂ) |r|,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ F p.2 / (p.2 ^ m - p.1)) (t, z) := by
    rw [abs_of_pos hr]
    intro z hz
    have ht' : ‖t‖ < r ^ m := by simpa using ht
    exact ((hF z (sphere_subset_closedBall hz)).comp analyticAt_snd).div
      ((analyticAt_snd.pow m).sub analyticAt_fst) ((isWeierstrassDisc_pow_sub hm hr ht').boundary z hz)
  refine (analyticAt_const (v := (2 * π * I)⁻¹) |>.mul (TauCeti.analyticAt_circleIntegral hh)).congr ?_
  filter_upwards [isOpen_ball.mem_nhds ht] with y hy
  exact (powerResidue_eq_circleIntegral (t := y) hm hr (by simpa using hy) hF).symm

theorem analyticAt_powerResidue (hm : 0 < m) (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (powerResidue m F) 0 := by
  obtain ⟨r, hr, he⟩ := nhds_basis_closedBall.mem_iff.mp hF.eventually_analyticAt
  exact analyticOnNhd_powerResidue hm hr (fun z hz ↦ he hz) 0 (mem_ball_self (pow_pos hr m))

end ComplexGeometry
