/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fourier/LittlewoodPaley/Kernel.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier kernels of the Littlewood–Paley cutoffs

The homogeneous cutoffs at integer scales and the positive-index inhomogeneous cutoffs each
give a family of dilates of a single Schwartz kernel. These estimates feed the uniform `Lᵖ`
block bounds, the commutator estimate and the Besov estimates.

* `ContDiffBump.memLp_fourierInv_littlewoodPaley`, `ContDiffBump.eLpNorm_fourierInv_littlewoodPaley`
  and `ContDiffBump.eLpNorm_one_fourierInv_littlewoodPaley_eq`: the homogeneous kernels belong to
  every `Lᵖ`. Dilation by `2^j` scales their `Lʳ` norms by `2^{jn(1 - 1/r)}` for `r ≠ 0` and
  preserves their `L¹` norm.
* `ContDiffBump.fourierInv_inhomogeneousLittlewoodPaley_succ_apply`: the positive-index kernel
  `𝓕⁻ ψ_{j+1}` is the pointwise dilate `2^{jn} 𝓕⁻ ψ₁ (2^j ·)`. The same norm scaling laws apply.
  At `r = 0` both sides of each norm identity are zero by convention.
* `ContDiffBump.eLpNorm_fourierInv_littlewoodPaley_ne_zero` and
  `ContDiffBump.eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_ne_zero`: on a nontrivial space
  each kernel has nonzero extended `Lʳ` seminorm for `r ≠ 0`.
* `ContDiffBump.integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ` and
  `ContDiffBump.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`: the
  `k`-th moments of the kernels `𝓕⁻ ψⱼ` are `O(2^{-jk})`.
* `ContDiffBump.integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ`: the
  totalized Bochner integrals with weight `‖x‖ ^ s` scale by `2^{-js}`. They are finite moments
  when the weighted kernel norm is integrable, and zero by convention otherwise.
* `ContDiffBump.integral_fourierInv_inhomogeneousLittlewoodPaley_succ_smul_apply_eq_zero`: the
  kernels have vanishing polynomial moments in any complex Banach space, since `ψ_{j+1}`
  vanishes near the origin. For an incomplete target, compose the polynomial with the
  embedding into its completion to obtain the same cancellation there.
* `exists_integrable_and_integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`,
  in the namespace `ContDiffBump`: the moments of real order `α ≥ 0` of the kernels `𝓕⁻ ψⱼ` are
  `O(2^{-jα})`.
* `ContDiffBump.integral_fourierInv_inhomogeneousLittlewoodPaley_succ`: the kernels `𝓕⁻ ψⱼ`,
  `j ≥ 1`, have integral zero.
* `ContDiffBump.fourierInv_inhomogeneousLittlewoodPaley_neg`: the kernels `𝓕⁻ ψⱼ` are even.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open Filter Topology FourierTransform
open scoped SchwartzMap

namespace ContDiffBump

section Homogeneous

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (φ : ContDiffBump (0 : V))

variable [MeasurableSpace V] [BorelSpace V]

end Homogeneous

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (φ : ContDiffBump (0 : E))

/-- Dilation by `2^j` scales the totalized Bochner integral of the kernel norm weighted by
`‖x‖ ^ s` by `2^{-js}`. This gives a finite real-order moment when the weighted norm is integrable.
For a nonintegrable weight times the kernel norm, both integrals are zero by convention. -/
theorem integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ (s : ℝ) (j : ℕ) :
    ∫ x, ‖x‖ ^ s * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x‖ =
      ((2 ^ j : ℝ) ^ s)⁻¹ *
        ∫ x, ‖x‖ ^ s * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) x‖ := by
  simp_rw [φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j]
  rw [TauCeti.integral_norm_rpow_mul_norm_fourierInv_comp_smul
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) s (inv_ne_zero (pow_ne_zero _ two_ne_zero)),
    abs_of_pos (by positivity), Real.inv_rpow (by positivity)]

/-- **The moments of the dyadic kernels scale with `j`.** The `k`-th moment
`∫ ‖x‖ ^ k ‖𝓕⁻ ψ_{j+1} x‖` is `2^{-jk}` times that of `𝓕⁻ ψ₁`. -/
theorem integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ (k j : ℕ) :
    ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x‖ =
      ((2 ^ j) ^ k)⁻¹ *
        ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) x‖ := by
  simpa only [Real.rpow_natCast] using
    φ.integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ k j

open scoped NNReal in
/-- **The `k`-th moments of the kernels `𝓕⁻ ψⱼ` are `O(2^{-jk})`.** There is `C`, depending only
on `φ` and `k`, with `∫ ‖x‖ ^ k ‖𝓕⁻ ψⱼ x‖ ≤ 2^{-jk} C` for every `j`. -/
theorem exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ j : ℕ,
      ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖ ≤
        ((2 ^ j) ^ k)⁻¹ * C := by
  set M : ℕ → ℝ := fun j ↦
    ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖
  have hM0 : 0 ≤ M 0 := MeasureTheory.integral_nonneg fun x ↦ by positivity
  refine ⟨⟨max (M 0) (2 ^ k * M 1), hM0.trans (le_max_left _ _)⟩, fun j ↦ ?_⟩
  rcases j with _ | j
  · rw [pow_zero, one_pow, inv_one, one_mul]
    exact le_max_left _ _
  · calc M (j + 1) = ((2 ^ (j + 1)) ^ k)⁻¹ * (2 ^ k * M 1) := by
          rw [pow_succ, mul_pow, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
          exact φ.integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ k j
      _ ≤ _ := by gcongr; exact le_max_right _ _

end ContDiffBump
