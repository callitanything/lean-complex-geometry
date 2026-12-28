/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Contour/Residue/Cutoff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Complex
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# The residue at an isolated singularity as the integral of a cutoff

Let `f` be holomorphic at every point of the closed disc `|z - c| ≤ R` other than a point `z₀` of
the open disc `|z - c| < R`, where `f` may have an isolated singularity of any kind (removable, a
pole or essential), and let `χ` be a real function, `C¹` at every point of the closed disc, equal to
`1` near `z₀` and vanishing on the circle `|z - c| = R`. The `1`-form
`(1 - χ) f dz` is then `C¹` at every point of the closed disc
(`TauCeti.Contour.contDiffAt_one_sub_mul_smul_dzForm`), it agrees with `f dz` on the boundary
circle, and away from `z₀` its exterior derivative is `-dχ ∧ f dz`, since `f dz` is closed
(`TauCeti.Contour.extDeriv_one_sub_mul_smul_dzForm_apply`).
Stokes' formula on the disc (`TauCeti.integral_extDeriv_closedBall`) together with the residue
theorem on a circle gives
`∫_{|z - c| ≤ R} d((1 - χ) f dz) = ∮_{|z - c| = R} f dz = 2πi · Res_{z₀} f`
(`TauCeti.Contour.integral_extDeriv_one_sub_mul_smul_dzForm_closedBall_eq_residue`), and in terms
of the derivative of the cutoff,
`∫_{|z - c| ≤ R} f · (i ∂ₓχ - ∂_yχ) = -2πi · Res_{z₀} f`
(`TauCeti.Contour.integral_mul_fderiv_sub_fderiv_closedBall_eq_neg_residue`).

This is the computation in a coordinate disc in the proof of the residue theorem on a compact
Riemann surface by Stokes' theorem: the contribution of an isolated singularity of a `1`-form, such
as a pole of a meromorphic `1`-form, to the integral of `d((1 - Σ χᵢ) ω)` is `2πi` times its
residue.

## Main declarations

* `TauCeti.Contour.integral_extDeriv_one_sub_mul_smul_dzForm_closedBall_eq_residue`: the integral
  of `d((1 - χ) f dz)` over the disc is `2πi · Res_{z₀} f`.
* `TauCeti.Contour.integral_mul_fderiv_sub_fderiv_closedBall_eq_neg_residue`: the same statement
  with the integrand written through the derivative of `χ`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 10.21 (the residue theorem, proved by Stokes' theorem with cutoffs at the poles).
-/

public section

noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped Real Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {χ : ℂ → ℝ} {c z₀ z : ℂ} {R : ℝ}

/-- The cutoff `1`-form `(1 - χ) f dz` vanishes near any point near which `χ = 1`. -/
private theorem one_sub_mul_smul_dzForm_eventuallyEq_zero (hχz : χ =ᶠ[𝓝 z] 1) :
    (fun y ↦ (((1 - χ y : ℝ) : ℂ) * f y) • dzForm) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [hχz] with y hy
  simp only [hy, Pi.one_apply, sub_self, ofReal_zero, zero_mul]
  exact zero_smul ℂ dzForm

/-- The cutoff `1`-form `(1 - χ) f dz` is `Cⁿ` at `z` when `χ` and `f` are, and also when `χ = 1`
near `z`, whatever `f` is. -/
theorem contDiffAt_one_sub_mul_smul_dzForm {n : WithTop ℕ∞} (hχ : ContDiffAt ℝ n χ z)
    (hf : ContDiffAt ℝ n f z ∨ χ =ᶠ[𝓝 z] 1) :
    ContDiffAt ℝ n (fun y ↦ (((1 - χ y : ℝ) : ℂ) * f y) • dzForm) z := by
  rcases hf with hf | hχz
  · exact ((ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.sub hχ)).mul hf).smul_const
      dzForm
  · exact contDiffAt_const.congr_of_eventuallyEq (one_sub_mul_smul_dzForm_eventuallyEq_zero hχz)

/-- **The residue as the integral of the exterior derivative of a cutoff `1`-form.** Let `f` be
holomorphic at every point of the closed disc of radius `R` about `c` other than a point `z₀` of the
open disc, a singularity of any kind, and let `χ` be a real function, `C¹` at every point of the
closed disc, equal to `1` near `z₀` and vanishing on the boundary circle. Then the integral of
`d((1 - χ) f dz)` over the disc is `2πi · Res_{z₀} f`. -/
theorem integral_extDeriv_one_sub_mul_smul_dzForm_closedBall_eq_residue (hz₀ : z₀ ∈ ball c R)
    (hfa : ∀ z ∈ closedBall c R, z ≠ z₀ → AnalyticAt ℂ f z)
    (hχ : ∀ z ∈ closedBall c R, ContDiffAt ℝ 1 χ z) (hχz₀ : χ =ᶠ[𝓝 z₀] 1)
    (hχR : ∀ z ∈ sphere c R, χ z = 0) :
    (∫ z in closedBall c R,
      extDeriv (fun y ↦ (((1 - χ y : ℝ) : ℂ) * f y) • dzForm) z ![1, I]) =
        2 * π * I * residue f z₀ := by
  have hR := (pos_of_mem_ball hz₀).le
  have hω : ∀ z ∈ closedBall c R,
      ContDiffAt ℝ 1 (fun y ↦ (((1 - χ y : ℝ) : ℂ) * f y) • dzForm) z := fun z hz ↦ by
    refine contDiffAt_one_sub_mul_smul_dzForm (hχ z hz) ?_
    by_cases hzz₀ : z = z₀
    · exact .inr (hzz₀ ▸ hχz₀)
    · exact .inl ((hfa z hz hzz₀).contDiffAt.restrict_scalars ℝ)
  rw [integral_extDeriv_closedBall hR hω, ← smul_eq_mul (2 * π * I : ℂ),
    ← circleIntegral_eq_residue hz₀ hfa,
    ← integral_neg_pi_pi_eq_circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [hχR _ (circleMap_mem_sphere c hR θ), mul_comm]

end TauCeti.Contour
