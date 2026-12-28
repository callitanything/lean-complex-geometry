/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Chris Birkbeck
-/
-- Modified copy of TauCeti/Analysis/Contour/Winding/Number/Circle/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Curve.Circle.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.LogDeriv


/-!
# The generalized winding number of a circle: `1` at the centre, `0` outside

For the counterclockwise circle `circleMap c R` traversed over `[0, 2π]`, this file evaluates the
generalized winding number `TauCeti.Contour.windingNumber` (Hungerbühler–Wasem Def 2.1) at two kinds
of points:

* at every **interior** point `w` — one with `dist w c < R` — the winding number is `1`
  (`windingNumber_circleMap_eq_one_of_dist_lt`), in particular at the **centre** `c`
  (`windingNumber_circleMap_center_eq_one`), and
* at every **exterior** point `w` — one with `R < dist w c` — it is `0`
  (`windingNumber_circleMap_eq_zero_of_lt_dist`).

Together these are the normalization `n_c(circle) = 1` and its companion "`n` is `0` outside". They
upgrade the raw index-integral value `windingNumber_circle` to statements about the `windingNumber`
*definition*, connecting the principal-value packaging to the elementary circle computation and to
Mathlib's disc Cauchy theory.

The exterior value rests on a fact Mathlib records as missing: the Cauchy-kernel integral
`∮_{C(c,R)} dz/(z − w)` for `w` *outside* the closed disc is not among the explicit
`circleIntegral.integral_sub_*` formulas (its docstring notes the case `|w − c| > R` is deferred to
Cauchy's theorem). We supply it here as `circleIntegral_sub_inv_eq_zero_of_lt_dist`, obtained from
`DiffContOnCl.circleIntegral_eq_zero`: for `w` off the closed disc, `z ↦ (z − w)⁻¹` is holomorphic
across the whole disc, so its circle integral vanishes.

## Main results

* `TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist` — the exterior Cauchy-kernel circle
  integral `∮_{C(c,R)} (z − w)⁻¹ = 0` for `R < dist w c`.
* `TauCeti.Contour.windingNumber_circleMap_eq_circleIntegral` — off the circle, the generalized
  winding number is `(2πi)⁻¹` times the ordinary Cauchy-kernel circle integral.
* `TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt` — `n_w(circle) = 1` for any `w` inside
  the disc.
* `TauCeti.Contour.indexIntegral_arc_interval` and `TauCeti.Contour.indexIntegral_arc` — the
  normalized index integral of a circular arc about its centre, `(b − a) / 2π` and `α / 2π`, with
  the specialization `windingNumber_circle` (the full circle, `1`). The two values the valence
  formula names by their points, `windingNumber_at_i` and `windingNumber_at_rho`, are in
  `ModelSector/Winding.lean`.
* `TauCeti.Contour.cauchyPVExistsAt_circleMap_comp_affine` — the index principal value of an
  affinely reparametrised circle exists.
* `TauCeti.Contour.windingNumber_circleMap_center` — an arc about its own centre has winding
  `(b − a) / 2π`, its angular extent, with the two specializations
  `TauCeti.Contour.windingNumber_circleMap_center_eq_one` (`n_c(circle) = 1`, over `[0, 2π]`) and
  `TauCeti.Contour.windingNumber_circleMap_center_eq_half` (`n_c(semicircle) = ½`, over `[0, π]`).
* `TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist` — `n_w(circle) = 0` for `w` outside
  the disc.
* `TauCeti.Contour.windingNumber_const_mul_exp` — for `c ≠ 0` and `k : ℤ`, the harmonic loop
  `t ↦ c * exp(2πikt)` on `[0, 1]` has winding number `k` about `0`.
* `TauCeti.Contour.integral_circleMap_index_arcs_eq` and
  `TauCeti.Contour.integral_circleMap_index_lower_arc` — about a point inside the circle, the index
  integrals over `[0, π]` and `[π, 2π]` add up to `2πi`, and the one over the lower semicircle,
  about a point above the centre's horizontal line, is `log (c + R - s) - log (c - R - s)`.
* `TauCeti.Contour.integral_circleMap_index_add_two_pi` — about a point inside the circle, the
  index integral over any interval `[α, α + 2π]` is `2πi`.

## Provenance

The arc index-integral material (`indexIntegral_arc_interval`, `indexIntegral_arc` and their
specialization `windingNumber_circle`) was migrated and adapted from the AINTLIB `LeanModularForms`
project (`ForMathlib/HungerbuhlerWasem/Crossing.lean`), specialised to the raw-function (`γ : ℝ → ℂ`
on `[a, b]`) design used here.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Complex Metric MeasureTheory Set

open scoped Interval

namespace TauCeti.Contour

/-- **The exterior Cauchy-kernel circle integral vanishes.** For a point `w` strictly outside the
closed disc of radius `R ≥ 0` about `c` (`R < dist w c`), the integral of the Cauchy kernel
`(z − w)⁻¹` around the circle is `0`. On the closed disc the kernel is holomorphic (its only
singularity `w` lies outside), so `DiffContOnCl.circleIntegral_eq_zero` applies. Mathlib's
`circleIntegral.integral_sub_inv_of_mem_ball` covers the *interior* case (value `2πi`) but leaves
this exterior case to Cauchy's theorem, which is exactly this argument. -/
theorem circleIntegral_sub_inv_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z => (z - w)⁻¹) ({w}ᶜ) := by
    intro z hz
    have hzw : z ≠ w := by simpa using hz
    exact ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hzw)).differentiableWithinAt
  have hsub : closedBall c R ⊆ ({w}ᶜ) := by
    intro z hz
    have hzc : dist z c ≤ R := mem_closedBall.mp hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact absurd hzc (not_le.mpr hw)
  exact (hdiff.diffContOnCl_ball hsub).circleIntegral_eq_zero hR

/-- Off the circle, the generalized winding number of `circleMap c R` over `[0, 2π]` about `w` is
the ordinary Cauchy-kernel circle integral, normalized by `(2πi)⁻¹`. The avoidance hypothesis
(`circleMap c R θ ≠ w` for all `θ`) collapses the principal value in `windingNumber` to the ordinary
integral, which is `∮_{C(c,R)} (z − w)⁻¹` up to the commutativity of the integrand's product. -/
theorem windingNumber_circleMap_eq_circleIntegral {c w : ℂ} {R : ℝ}
    (havoid : ∀ θ, circleMap c R θ ≠ w) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(c, R), (z - w)⁻¹ := by
  have hcont : ContinuousOn (circleMap c R) (Set.uIcc 0 (2 * Real.pi)) :=
    (continuous_circleMap c R).continuousOn
  have hderiv : Continuous (fun θ => deriv (circleMap c R) θ) :=
    Complex.continuous_deriv_circleMap c R
  have hint : IntervalIntegrable
      (fun t => (circleMap c R t - w)⁻¹ * deriv (circleMap c R) t) MeasureTheory.volume
      0 (2 * Real.pi) :=
    intervalIntegrable_inv_sub_mul_deriv hcont (fun t _ => havoid t)
      (hderiv.intervalIntegrable _ _)
  rw [windingNumber_eq_integral_of_avoidance hcont (fun t _ => havoid t) hint]
  congr 1
  simp only [circleIntegral, smul_eq_mul]
  exact intervalIntegral.integral_congr fun θ _ => mul_comm _ _

/-- **`n_w(circle) = 1` inside the disc** — the interior value at an arbitrary point. For a point
`w` strictly inside the disc (`dist w c < R`, so `0 < R`), the generalized winding number of the
counterclockwise circle `circleMap c R` over `[0, 2π]` about `w` is `1`: the kernel integral
`∮_{C(c,R)} (z − w)⁻¹` is `2πi` by `circleIntegral.integral_sub_inv_of_mem_ball`, and the `(2πi)⁻¹`
normalization of `windingNumber_circleMap_eq_circleIntegral` cancels it to `1`. -/
theorem windingNumber_circleMap_eq_one_of_dist_lt {c w : ℂ} {R : ℝ} (hw : dist w c < R) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w = 1 := by
  have havoid : ∀ θ, circleMap c R θ ≠ w := fun θ => circleMap_ne_mem_ball (mem_ball.mpr hw) θ
  rw [windingNumber_circleMap_eq_circleIntegral havoid,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hw)]
  exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero

/-- **`n_w(circle) = 0` outside the disc** — the "`n` is `0` outside" companion to the centre
normalization. For a point `w` strictly outside the closed disc (`R < dist w c`, with `R ≥ 0`), the
generalized winding number of `circleMap c R` over `[0, 2π]` about `w` vanishes: the kernel is
holomorphic across the disc, so the Cauchy-kernel circle integral is `0`. -/
theorem windingNumber_circleMap_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : windingNumber (circleMap c R) 0 (2 * Real.pi) w = 0 := by
  have havoid : ∀ θ, circleMap c R θ ≠ w := fun θ =>
    ne_of_mem_of_not_mem (circleMap_mem_closedBall c hR θ)
      (fun h => absurd (mem_closedBall.mp h) (not_le.mpr hw))
  rw [windingNumber_circleMap_eq_circleIntegral havoid,
    circleIntegral_sub_inv_eq_zero_of_lt_dist hR hw, mul_zero]

section InteriorArcs

variable {c : ℂ} {R : ℝ}

end InteriorArcs

end TauCeti.Contour

end
