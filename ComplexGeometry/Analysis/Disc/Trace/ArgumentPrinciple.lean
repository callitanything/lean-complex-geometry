module

import ComplexGeometry.Analysis.Residue.DiscLogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros

/-!
# A weighted argument principle with holomorphic parameters
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- The contour expression makes sense without choosing any branches of
the zeros. On a Weierstrass disc it is the sum of the values of the
weight, with multiplicities. -/
def discTrace (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(c, r), logDeriv f z * g z

variable {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}

theorem IsWeierstrassDisc.trace_eq_sum (h : IsWeierstrassDisc f c r)
    (hg : AnalyticOnNhd ℂ g (closedBall c r)) :
    discTrace f g c r = ∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℂ) * g y := by
  obtain ⟨H, hH, he⟩ := h.exists_regular_logDeriv
  let R := fun z ↦ H z * g z
  let p (y z : ℂ) := (z - y)⁻¹ • ((analyticOrderNatAt f y : ℂ) * g z)
  have hR : AnalyticOnNhd ℂ R (closedBall c r) := fun z hz ↦ (hH z hz).mul (hg z hz)
  have hzero : (∮ z in C(c, r), R z) = 0 :=
    (hR.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
      h.pos.le
  have hp (y) (hy : y ∈ h.zeros) : ContinuousOn (p y) (sphere c r) := by
    have hn : ∀ z ∈ sphere c r, z - y ≠ 0 := fun z hz ↦ sub_ne_zero.mpr
      (sphere_disjoint_ball.ne_of_mem hz (h.mem_ball_of_mem_zeros hy))
    exact ((continuousOn_id.sub continuousOn_const).inv₀ hn).smul
      (continuousOn_const.mul (hg.continuousOn.mono sphere_subset_closedBall))
  have hs : EqOn (fun z ↦ logDeriv f z * g z)
      (fun z ↦ R z + ∑ y ∈ h.zeros, p y z) (sphere c r) := by
    intro z hz
    dsimp only
    rw [he z hz, add_mul, Finset.sum_mul]
    apply congrArg (R z + ·)
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [p, smul_eq_mul]
    ring
  have hsum : ContinuousOn (fun z ↦ ∑ y ∈ h.zeros, p y z) (sphere c r) :=
    continuousOn_finsetSum _ hp
  rw [discTrace, circleIntegral.integral_congr h.pos.le hs,
    circleIntegral.integral_add ((hR.continuousOn.mono sphere_subset_closedBall).circleIntegrable
      h.pos.le) (hsum.circleIntegrable h.pos.le), hzero, zero_add,
    circleIntegral.integral_fun_sum (fun y hy ↦ (hp y hy).circleIntegrable h.pos.le),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  have hh : DifferentiableOn ℂ (fun z ↦ (analyticOrderNatAt f y : ℂ) * g z)
      (closedBall c r) := hg.differentiableOn.const_mul _
  dsimp only [p]
  rw [hh.circleIntegral_sub_inv_smul (h.mem_ball_of_mem_zeros hy), smul_eq_mul,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

theorem IsWeierstrassDisc.trace_one (h : IsWeierstrassDisc f c r) :
    discTrace f (fun _ ↦ 1) c r = h.degree := by
  rw [h.trace_eq_sum (fun _ _ ↦ analyticAt_const)]
  simp [degree]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E × ℂ → ℂ}

theorem analyticAt_deriv_snd {a : E × ℂ} (h : AnalyticAt ℂ F a) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ deriv (fun z ↦ F (p.1, z)) p.2) a := by
  let e : (E × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))
  apply ((e.analyticAt _).comp h.fderiv).congr
  filter_upwards [h.eventually_analyticAt] with p hp
  have hd : HasDerivAt (fun z : ℂ ↦ (p.1, z)) ((0 : E), (1 : ℂ)) p.2 :=
    HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ (p.1, z)) p.2
    hp.differentiableAt.hasFDerivAt hd).deriv.symm

/-- Only joint analyticity on the bounding circle and nonvanishing
there are needed for analytic dependence of this integral. -/
theorem analyticAt_discTrace [FiniteDimensional ℂ E] {a : E} (hr : 0 < r)
    (hF : ∀ z ∈ sphere c r, AnalyticAt ℂ F (a, z))
    (hn : ∀ z ∈ sphere c r, F (a, z) ≠ 0)
    (hG : ∀ z ∈ sphere c r, AnalyticAt ℂ G (a, z)) :
    AnalyticAt ℂ (fun x ↦ discTrace (fun z ↦ F (x, z)) (fun z ↦ G (x, z)) c r) a := by
  let K := fun p : E × ℂ ↦ logDeriv (fun z ↦ F (p.1, z)) p.2 * G p
  have hh (z) (hz : z ∈ sphere c |r|) : AnalyticAt ℂ K (a, z) := by
    rw [abs_of_pos hr] at hz
    exact ((analyticAt_deriv_snd (hF z hz)).div (hF z hz) (hn z hz)).mul (hG z hz)
  exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hh)

end ComplexGeometry
