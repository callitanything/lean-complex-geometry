/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Laurent/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Topology.MetricSpace.EBall

/-!
# Circle Laurent coefficients

The circle integral defining a Laurent coefficient is independent of its positive radius
provided the function is continuous on the intervening closed annulus and complex
differentiable outside a countable exceptional set in its open interior.
This result does not assume that the function extends across the center: isolated essential
singularities are allowed. When the function is instead continuous on the whole closed disc
bounded by the circle and complex differentiable off a countable set in the open disc, its
negative-degree coefficients vanish
(`circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg`). When `f` is
complex-differentiable on a circle with circle-integrable derivative, integrating around the
circle also expresses the Laurent coefficients of `deriv f` in terms of those of `f`
(`circleLaurentCoeff_deriv_of_differentiableAt`, `circleLaurentCoeff_deriv`).
Iterating, the coefficient of degree `n - m` of the `m`-th derivative is the falling factorial
`n (n - 1) ⋯ (n - m + 1)` times the coefficient of degree `n` (`circleLaurentCoeff_iteratedDeriv`).

The construction uses Mathlib's Cauchy-Goursat theorem for annuli,
`Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable`.

For the classical Cauchy and Laurent formulas, see John B. Conway,
*Functions of One Complex Variable I*, Chapters IV (Complex Integration) and V (Singularities).
-/

public section

open Complex Set Metric Filter
open scoped Real ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficient of degree `n` extracted by a circle of radius `R` centered at `c`.
For functions continuous on a closed annulus and complex differentiable outside a countable
set in its interior, `circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable`
makes this independent of the choice of circle within that annulus. -/
noncomputable def circleLaurentCoeff (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℤ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c) ^ (-n - 1) • f z

/-- The circle-integral formula for the integer-indexed Laurent coefficient. -/
theorem circleLaurentCoeff_def (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℤ) :
    circleLaurentCoeff f c R n =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c) ^ (-n - 1) • f z := (rfl)

/-- On the degenerate circle of radius zero every coefficient vanishes. -/
@[simp] theorem circleLaurentCoeff_radius_zero (f : ℂ → E) (c : ℂ) (n : ℤ) :
    circleLaurentCoeff f c 0 n = 0 := by
  simp only [circleLaurentCoeff_def, circleIntegral.integral_radius_zero, smul_zero]

/-- The nonnegative Laurent coefficients are exactly the coefficients of Mathlib's
Cauchy power series, even for the degenerate circle of radius zero. -/
theorem circleLaurentCoeff_natCast (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) :
    circleLaurentCoeff f c R (n : ℤ) = (cauchyPowerSeries f c R).coeff n := by
  have h := (cauchyPowerSeries f c R).apply_eq_pow_smul_coeff (n := n) (z := 1)
  rw [one_pow, one_smul] at h
  rw [← h, cauchyPowerSeries_apply, circleLaurentCoeff_def]
  simp only [one_div, smul_smul,
    show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]

/-- On a closed disc on which `g` is complex differentiable, the nonnegative circle Laurent
coefficients of `g` are its Taylor coefficients at the centre. -/
theorem _root_.DifferentiableOn.circleLaurentCoeff_natCast_eq_iteratedDeriv [CompleteSpace E]
    {g : ℂ → E} {c : ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (closedBall c R)) (hR : 0 < R)
    (n : ℕ) : circleLaurentCoeff g c R n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n g c := by
  lift R to NNReal using hR.le
  rw [circleLaurentCoeff_natCast, iteratedDeriv_eq_iteratedFDeriv,
    ← (hg.hasFPowerSeriesOnBall (by exact_mod_cast hR)).factorial_smul 1 n,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]
  -- The coefficient `p.coeff n` is `p n` evaluated at the constant vector `1`.
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul]

/-- Coefficient extraction depends only on the values on the integrating circle. -/
theorem circleLaurentCoeff_congr {f g : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hfg : EqOn f g (sphere c R)) (n : ℤ) :
    circleLaurentCoeff f c R n = circleLaurentCoeff g c R n := by
  rw [circleLaurentCoeff_def, circleLaurentCoeff_def]
  congr 1
  exact circleIntegral.integral_congr hR (fun z hz => by rw [hfg hz])

/-- Extracting coefficients commutes with complex scalar multiplication. -/
@[simp] theorem circleLaurentCoeff_smul (a : ℂ) (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℤ) :
    circleLaurentCoeff (fun z => a • f z) c R n = a • circleLaurentCoeff f c R n := by
  simp only [circleLaurentCoeff_def, smul_comm _ a, circleIntegral.integral_smul]

/-- Multiplying a function by `(z - c) ^ m` shifts its coefficients by `m`: the coefficient of
degree `n` of `(z - c) ^ m • f z` is the coefficient of degree `n - m` of `f`. -/
theorem circleLaurentCoeff_sub_zpow_smul_apply (f : ℂ → E) (c : ℂ) (R : ℝ) (m n : ℤ) :
    circleLaurentCoeff (fun z => (z - c) ^ m • f z) c R n = circleLaurentCoeff f c R (n - m) := by
  rcases eq_or_ne R 0 with (rfl | hR)
  · simp only [circleLaurentCoeff_radius_zero]
  simp only [circleLaurentCoeff_def, circleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hz : circleMap c R θ - c ≠ 0 := sub_ne_zero.2 (circleMap_ne_center hR)
  simp only [smul_smul, ← zpow_add₀ hz]
  congr 3
  ring

/-- Extracting coefficients is additive for functions integrable on the circle. -/
theorem circleLaurentCoeff_add {f g : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) (n : ℤ) :
    circleLaurentCoeff (fun z => f z + g z) c R n =
      circleLaurentCoeff f c R n + circleLaurentCoeff g c R n := by
  rcases eq_or_ne R 0 with (rfl | hR)
  · simp only [circleLaurentCoeff_radius_zero, add_zero]
  have hc : c ∉ sphere c |R| := by simpa [eq_comm] using hR
  simp only [circleLaurentCoeff_def, smul_add]
  rw [circleIntegral.integral_add (hf.sub_zpow_smul (-n - 1) hc)
    (hg.sub_zpow_smul (-n - 1) hc), smul_add]

/-- The Laurent coefficient does not change when a circle moves through a closed annulus
on which the function is continuous and complex differentiable away from a countable
exceptional set in the open annulus. -/
theorem circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {s : Set ℂ} (hs : s.Countable)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) (n : ℤ) :
    circleLaurentCoeff f c R n = circleLaurentCoeff f c r n := by
  have hn : ∀ z ∈ closedBall c R \ ball c r, z - c ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr fun h => hz.2 (h.symm ▸ mem_ball_self hr)
  unfold circleLaurentCoeff
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR hs
  · exact ((continuousOn_id.sub continuousOn_const).zpow₀ (-n - 1)
      fun z hz => Or.inl (hn z hz)).smul hc
  · intro z hz
    have hzA : z ∈ closedBall c R \ ball c r :=
      ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
    exact ((differentiableAt_id.sub_const c).zpow (Or.inl (hn z hzA))).smul (hd z hz)

/-- The negative-degree Laurent coefficients vanish on a circle bounding a closed disc on which the
function is continuous and complex differentiable away from a countable exceptional set in the open
disc. This is Mathlib's Cauchy-Goursat theorem for discs,
`Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable`, applied to
`(z - c) ^ (-n - 1) • f z`. -/
theorem circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg
    {f : ℂ → E} {c : ℂ} {R : ℝ} {s : Set ℂ} (hR : 0 ≤ R) (hs : s.Countable)
    (hc : ContinuousOn f (closedBall c R)) (hd : ∀ z ∈ ball c R \ s, DifferentiableAt ℂ f z)
    {n : ℤ} (hn : n < 0) : circleLaurentCoeff f c R n = 0 := by
  have hk : 0 ≤ -n - 1 := by omega
  have hzero : (∮ z in C(c, R), (z - c) ^ (-n - 1) • f z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR hs
      (((continuousOn_id.sub continuousOn_const).zpow₀ _ fun _ _ => Or.inr hk).smul hc)
      (fun z hz => ((differentiableAt_id.sub_const c).zpow (Or.inr hk)).smul (hd z hz))
  rw [circleLaurentCoeff_def, hzero, smul_zero]

variable [CompleteSpace E]

end TauCeti
