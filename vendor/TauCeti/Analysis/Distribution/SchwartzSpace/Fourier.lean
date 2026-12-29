/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/SchwartzSpace/Fourier.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Derivatives of Schwartz functions on the Fourier side

The Fourier transform turns the directional derivative `∂_v` on Schwartz space into
multiplication by `2πi ⟪ξ, v⟫` (Mathlib's `SchwartzMap.fourier_lineDerivOp_eq`). This file
records the pointwise consequences for second-order operators: with Mathlib's normalization of the
Fourier transform,

* `𝓕 (∂_v ∂_w u) ξ = -(2π)² ⟪ξ, v⟫ ⟪ξ, w⟫ 𝓕 u ξ`, and
* `𝓕 (Δ u) ξ = -(2π)² ‖ξ‖² 𝓕 u ξ`.

Since `∑ᵢ ∑ⱼ ⟪ξ, bᵢ⟫² ⟪ξ, bⱼ⟫² = ‖ξ‖⁴` for an orthonormal basis `b`, Plancherel's theorem turns
these into the identity

`∑ᵢ ∑ⱼ ‖∂_{bᵢ} ∂_{bⱼ} u‖²_{L²} = ‖Δ u‖²_{L²}`,

so the Laplacian controls the whole Hessian of `u` in `L²`. This is the `p = 2` case of the
Calderón–Zygmund estimate `‖D²u‖_{Lᵖ} ≤ C ‖Δu‖_{Lᵖ}`, and the `L²` input to elliptic regularity
for the Laplacian on `ℝⁿ`.

Fourier multipliers are additive in their symbol and commute with the Laplacian. For every
bilinear pairing `∫ M (f x) (h x)` of Schwartz functions, the transpose of the multiplier with
symbol `g` is the multiplier with the reflected symbol `g (-ξ)`; in particular a multiplier with an
even symbol, such as the Bessel potential `⟨ξ⟩ ^ s`, is symmetric.
The bilinear pairing of two Fourier transforms is the spatial pairing
with the reflection `R g (x) = g (-x)`, `∫ M (𝓕 f) (𝓕 g) = ∫ M f (R g)`, so an operator with
spatial transpose `S` has the Fourier-side transpose `R ∘ S ∘ R`.

For the inverse Fourier transform, iterating Mathlib's `SchwartzMap.fourierInv_lineDerivOp_eq`
gives `𝓕⁻ (∂_m^N σ) x = (-2πi ⟪x, m⟫) ^ N 𝓕⁻ σ x`, the inverse Fourier transform commutes with
postcomposition by a continuous linear map, and Mathlib's `norm_fourier_toL2_eq` gives
Plancherel's theorem `‖𝓕⁻ f‖_{L²} = ‖f‖_{L²}`.

The moments of a Schwartz function `K` are the derivatives of its Fourier transform at the origin,
`D^n (𝓕 K) 0 (m₁, …, mₙ) = (-2πi)ⁿ ∫ ⟪y, m₁⟫ ⋯ ⟪y, mₙ⟫ K y`. So if `D^n (𝓕 K) 0 = 0`, as happens
for every `n` when `𝓕 K` vanishes near the origin, then `K` annihilates every homogeneous
polynomial of degree `n`: `∫ K y • A (y, …, y) = 0` for every continuous `n`-multilinear map `A`.
This is the cancellation of the kernels of Littlewood–Paley blocks against Taylor polynomials.

For a Schwartz function `φ` and a nonzero `ε`, the *cut-off exponential*
`y ↦ exp(i ⟪y, ξ⟫) φ(ε y) v` is a Schwartz function whose Fourier transform
`|ε|⁻ⁿ 𝓕 φ (ε⁻¹ (ζ - ξ / 2π)) v` concentrates at the frequency `ξ / 2π` as `ε → 0`.

## Main declarations

* `SchwartzMap.integral_fourierInv_eq_apply_zero`: the integral of the inverse transform is the
  value at the origin for a complex Banach target.
* `SchwartzMap.fourier_dilate_apply`: the Fourier transform of a nonzero scalar dilation is
  `|c ^ d|⁻¹ • 𝓕 f (c⁻¹ • y)` in dimension `d`, via `TauCeti.fourier_comp_smul`.
* `SchwartzMap.fourierMultiplierCLM_add`: Fourier multipliers are additive in the symbol.
* `SchwartzMap.fourier_fourierMultiplierCLM_apply`: on the Fourier side a Fourier multiplier is
  multiplication by its symbol.
* `SchwartzMap.fourierMultiplierCLM_laplacian`: Fourier multipliers commute with the Laplacian.
* `SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM`: the Bessel
  multipliers of orders `t` and `t'` compose to the one of order `t + t'`.
* `SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_neg_comp_fourierMultiplierCLM`: the Bessel
  multiplier of order `-t` inverts the one of order `t`.
* `SchwartzMap.fourierMultiplierCLM_one_add_norm_sq`: the Bessel multiplier of order `2` is
  `1 - (2π)⁻² Δ`.
* `SchwartzMap.fourierInv_apply_eq_fourier_neg`: `𝓕⁻ f x = 𝓕 f (-x)`.
* `SchwartzMap.integral_fourier_eq`: `∫ 𝓕 f = f 0`.
* `SchwartzMap.fourier_smulLeftCLM_fourierInv_eq`: `𝓕 (g • 𝓕⁻ f) = 𝓕⁻ (g (-·) • 𝓕 f)`.
* `SchwartzMap.integral_bilin_fourierMultiplierCLM_eq`: the transpose of a Fourier multiplier for
  bilinear pairings has the reflected symbol, `∫ M (T_g f) h = ∫ M f (T_{g (-·)} h)`.
* `SchwartzMap.fourier_fourier_apply`: `𝓕 (𝓕 f) x = f (-x)`.
* `SchwartzMap.integral_bilin_fourier_fourier`: bilinear Plancherel,
  `∫ M (𝓕 f ξ) (𝓕 g ξ) dξ = ∫ M (f x) (g (-x)) dx`.
* `SchwartzMap.integral_bilin_fourier_fourier_eq_of_forall_integral_bilin_eq`: an operator with
  transpose `S` for the spatial pairings has the transpose `R ∘ S ∘ R` for the Fourier-side
  pairings.

* `SchwartzMap.fourier_lineDerivOp_apply`: the Fourier transform of a directional derivative.
* `SchwartzMap.support_fourier_lineDerivOp_subset`,
  `SchwartzMap.support_fourier_iteratedLineDerivOp_subset`: differentiation does not enlarge the
  support of the Fourier transform.
* `SchwartzMap.fourier_compSubConstCLM_apply`, `SchwartzMap.support_fourier_compSubConstCLM`:
  translation multiplies the Fourier transform by a phase and keeps its support.
* `SchwartzMap.fourierMultiplierCLM_compSubConstCLM`: Fourier multipliers commute with
  translations.
* `SchwartzMap.fourier_compCLMOfContinuousLinearEquiv_apply`,
  `SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_apply`,
  `SchwartzMap.fourier_compCLMOfContinuousLinearEquiv`,
  `SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv`: composition with a linear isometry
  equivalence commutes with the Fourier transform and its inverse, `𝓕 (u ∘ A) ξ = 𝓕 u (A ξ)`.
* `SchwartzMap.fourierInv_reflectTranslateCLM_apply`: the inverse Fourier transform of the
  reflected translate `z ↦ u (x - z)` is `𝐞 ⟪ζ, x⟫ • 𝓕 u ζ`.
* `SchwartzMap.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv`:
  composition with a linear isometry equivalence `A` carries the Fourier multiplier with symbol `g`
  to the one with symbol `g ∘ A`, `T_{g ∘ A} (f ∘ A) = (T_g f) ∘ A`.
* `SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply`: the Fourier transform of a second
  directional derivative.
* `SchwartzMap.fourier_laplacian_apply`: the Fourier transform of the Laplacian.
* `SchwartzMap.fourierInv_iterate_lineDerivOp_apply`: the inverse Fourier transform of an
  iterated directional derivative, `𝓕⁻ (∂_m^N σ) x = (-2πi ⟪x, m⟫) ^ N 𝓕⁻ σ x`.
* `SchwartzMap.norm_fourierInv_iterate_lineDerivOp_sq`: its consequence for squared norms,
  `‖𝓕⁻ (∂_m^N σ) x‖² = (2π) ^ (2N) ⟪x, m⟫ ^ (2N) ‖𝓕⁻ σ x‖²`.
* `SchwartzMap.exists_seminorm_fourier_le_sum_seminorm`: each seminorm `‖ξ‖ ^ k ‖𝓕 g ξ‖` of the
  Fourier transform is bounded by finitely many Schwartz seminorms of `g`.
* `SchwartzMap.fourier_postcompCLM_apply`, `SchwartzMap.fourierInv_postcompCLM_apply`: the
  Fourier transform and its inverse commute with postcomposition by a continuous linear map.
* `SchwartzMap.norm_toLp_fourierMultiplierCLM_eq`: Plancherel's theorem for Fourier multipliers,
  `‖𝓕⁻ (w • 𝓕 f)‖_{L²} = ‖w • 𝓕 f‖_{L²}`.
* `SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq`: the squared `L²` norms of the
  second derivatives along an orthonormal basis sum to the squared `L²` norm of the Laplacian.
* `SchwartzMap.iteratedFDeriv_fourier_zero_apply`: the moments of a Schwartz function are the
  derivatives of its Fourier transform at the origin.
* `SchwartzMap.integral_smul_apply_eq_zero_of_iteratedFDeriv_fourier_eq_zero`: a Schwartz function
  whose Fourier transform has vanishing `n`-th derivative at the origin annihilates the
  homogeneous polynomials of degree `n`.
* `SchwartzMap.cutoffExponential`: the cut-off exponential `y ↦ exp(i ⟪y, ξ⟫) φ(ε y) v`.
* `SchwartzMap.fourier_cutoffExponential`: its Fourier transform.
* `SchwartzMap.tendsto_integral_mul_cutoffExponential`: as `ε → 0`, it tends to the exponential
  `φ(0) exp(i ⟪y, ξ⟫)` as a tempered distribution, tested against integrable functions.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 9.4.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Proposition 2.2.11 (the Fourier transform
  commutes with orthogonal changes of variables).
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace Real Laplacian LineDeriv
open FourierTransform MeasureTheory

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

section NotCompleteSpace

variable [NormedSpace ℂ F]

/-- Into a space which is not complete, the Fourier transform of a Schwartz function is `0`: the
Bochner integral defining it is `0`. -/
theorem fourier_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (f : 𝓢(E, F)) : 𝓕 f = 0 := by
  ext ξ
  simp [fourier_coe, Real.fourier_eq, integral_of_not_completeSpace hF]

/-- Into a space which is not complete, the inverse Fourier transform of a Schwartz function is
`0`. -/
theorem fourierInv_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (f : 𝓢(E, F)) :
    𝓕⁻ f = 0 := by
  ext ξ
  simp [fourierInv_coe, Real.fourierInv_eq, integral_of_not_completeSpace hF]

end NotCompleteSpace

section FourierMultiplier

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace ℂ F] [NormedSpace 𝕜 F]
  [SMulCommClass ℂ 𝕜 F]

/-- The inverse Fourier transform of a Schwartz function is its Fourier transform at the reflected
point. This is the Schwartz-space form of Mathlib's `Real.fourierInv_eq_fourier_neg`. -/
theorem fourierInv_apply_eq_fourier_neg (f : 𝓢(E, F)) (x : E) : 𝓕⁻ f x = 𝓕 f (-x) := by
  simp [fourierInv_apply_eq]

/-- Exchanging the two Fourier transforms in `𝓕 (g • 𝓕⁻ f)` reflects the symbol: it is the
Fourier multiplier `𝓕⁻ (g (-ξ) • 𝓕 f)`. This is the identity behind the transpose of a Fourier
multiplier on tempered distributions, which Mathlib defines through the first form. -/
theorem fourier_smulLeftCLM_fourierInv_eq {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (f : 𝓢(E, F)) :
    𝓕 (smulLeftCLM F g (𝓕⁻ f)) = fourierMultiplierCLM F (fun ξ ↦ g (-ξ)) f := by
  have hcomp : (smulLeftCLM F g (𝓕⁻ f) : E → F) =
      (smulLeftCLM F (fun ξ ↦ g (-ξ)) (𝓕 f) : E → F) ∘ LinearIsometryEquiv.neg ℝ := by
    ext y
    simp [smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply (g := fun ξ ↦ g (-ξ)) (by fun_prop),
      fourierInv_apply_eq_fourier_neg]
  ext x
  simp only [fourierMultiplierCLM_apply, fourierInv_apply_eq_fourier_neg]
  rw [fourier_coe, hcomp, Real.fourier_comp_linearIsometry]
  simp [fourier_coe]

variable [CompleteSpace F]

/-- The Bessel multipliers compose additively on Schwartz functions: the Fourier multipliers with
symbols `⟨ξ⟩ ^ t'` and then `⟨ξ⟩ ^ t` give the one with symbol `⟨ξ⟩ ^ (t + t')`. -/
theorem fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM (t t' : ℝ) (ψ : 𝓢(E, F)) :
    fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ))
        (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t' / 2) : ℝ) : ℂ)) ψ) =
      fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((t + t') / 2) : ℝ) : ℂ)) ψ := by
  have h : ((fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) *
      fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t' / 2) : ℝ) : ℂ)) =
      fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((t + t') / 2) : ℝ) : ℂ) := by
    ext x
    rw [Pi.mul_apply, ← Complex.ofReal_mul, TauCeti.one_add_norm_sq_rpow_add]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop), h]

end FourierMultiplier

section BilinearPlancherel

variable [NormedSpace ℂ F] [CompleteSpace F] {G K : Type*} [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [NormedSpace ℂ K]

end BilinearPlancherel

section normed

variable [NormedSpace ℂ F]

/-- The Fourier transform of the directional derivative `∂_v u` of a Schwartz function is `𝓕 u`
multiplied by `2πi ⟪ξ, v⟫`. -/
theorem fourier_lineDerivOp_apply (u : 𝓢(E, F)) (v ξ : E) :
    𝓕 (∂_{v} u) ξ = ((2 * π * Complex.I) * ⟪ξ, v⟫) • 𝓕 u ξ := by
  have hv : (inner ℝ · v : E → ℝ).HasTemperateGrowth := by fun_prop
  rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply hv, ← Complex.coe_smul,
    smul_smul]

/-- The Fourier transform of an iterated directional derivative is multiplication by the
product of the corresponding linear Fourier symbols. -/
theorem fourier_iteratedLineDerivOp_apply (u : 𝓢(E, F)) {k : ℕ} (v : Fin k → E) (ξ : E) :
    𝓕 (∂^{v} u) ξ = (∏ j, ((2 * π * Complex.I) * ⟪ξ, v j⟫)) • 𝓕 u ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, fourier_lineDerivOp_apply, ih,
      smul_smul, Fin.prod_univ_succ]
    simp only [Fin.tail_def]

/-- Differentiating `N` times along `m` multiplies the inverse Fourier transform by
`(-2πi ⟪x, m⟫) ^ N`. -/
theorem fourierInv_iterate_lineDerivOp_apply (σ : 𝓢(E, F)) (m : E) (N : ℕ) (x : E) :
    𝓕⁻ ((∂_{m})^[N] σ) x = (-(2 * π * Complex.I) * ⟪x, m⟫) ^ N • 𝓕⁻ σ x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : (inner ℝ · m : E → ℝ).HasTemperateGrowth := by fun_prop
    rw [Function.iterate_succ_apply', fourierInv_lineDerivOp_eq, smul_apply,
      smulLeftCLM_apply_apply hm, ih, pow_succ, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- Differentiating `N` times along `m` multiplies the squared norm of the inverse Fourier
transform by `(2π) ^ (2N) ⟪x, m⟫ ^ (2N)`. -/
theorem norm_fourierInv_iterate_lineDerivOp_sq (σ : 𝓢(E, F)) (m : E) (N : ℕ) (x : E) :
    ‖𝓕⁻ ((∂_{m})^[N] σ) x‖ ^ 2 = (2 * π) ^ (2 * N) * (⟪x, m⟫ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2) := by
  rw [fourierInv_iterate_lineDerivOp_apply, norm_smul, mul_pow, norm_pow, norm_mul, norm_neg,
    Complex.norm_real, Complex.norm_mul, Complex.norm_I, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    ← (even_two_mul N).pow_abs ⟪x, m⟫]
  ring

/-- The Fourier transform is continuous on Schwartz space, so each seminorm
`‖ξ‖ ^ k ‖𝓕 g ξ‖` of `𝓕 g` is bounded by a constant times finitely many seminorms of `g`. -/
theorem exists_seminorm_fourier_le_sum_seminorm (k : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧ ∀ g : 𝓢(E, F),
      SchwartzMap.seminorm ℂ k 0 (𝓕 g) ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 g := by
  have hq : Continuous ((SchwartzMap.seminorm ℂ k 0).comp (fourierCLM ℂ 𝓢(E, F)).toLinearMap) :=
    ((schwartz_withSeminorms ℂ _ _).continuous_seminorm (k, 0)).comp (fourierCLM ℂ _).continuous
  obtain ⟨s, c, -, hc⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ _ _) _ hq
  refine ⟨s, c, c.val_nonneg, fun g ↦ (hc g).trans_eq ?_⟩
  simp [schwartzSeminormFamily, NNReal.smul_def]

/-- The Fourier transform of a Schwartz function commutes with postcomposition by a continuous
complex-linear map: `𝓕 (L ∘ f) = L ∘ 𝓕 f`. -/
@[simp]
theorem fourier_postcompCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G) (f : 𝓢(E, F)) (x : E) :
    𝓕 (postcompCLM L f) x = L (𝓕 f x) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq, ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · refine f.integrable.norm.mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        f.continuous).aestronglyMeasurable
    · simp [Circle.norm_smul]

/-- The inverse Fourier transform of a Schwartz function commutes with postcomposition by a
continuous complex-linear map: `𝓕⁻ (L ∘ f) = L ∘ 𝓕⁻ f`. -/
@[simp]
theorem fourierInv_postcompCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G) (f : 𝓢(E, F)) (x : E) :
    𝓕⁻ (postcompCLM L f) x = L (𝓕⁻ f x) := by
  rw [fourierInv_coe, fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq,
    ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · refine f.integrable.norm.mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        f.continuous).aestronglyMeasurable
    · simp [Circle.norm_smul]

end normed

section CutoffExponential

variable [NormedSpace ℂ F]

end CutoffExponential

section Moments

variable [NormedSpace ℂ F]

end Moments

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Plancherel for Fourier multipliers.** For a symbol `w` of temperate growth, the `L²` norm
of the Fourier multiplier `𝓕⁻ (w • 𝓕 f)` of a Schwartz function is the `L²` norm of `w • 𝓕 f`. -/
theorem norm_toLp_fourierMultiplierCLM_eq {w : E → ℂ} (hw : w.HasTemperateGrowth)
    (f : 𝓢(E, F)) :
    ‖(fourierMultiplierCLM F w f).toLp 2‖ = (eLpNorm (fun ξ ↦ w ξ • 𝓕 f ξ) 2 volume).toReal := by
  rw [← norm_fourier_toL2_eq, fourierMultiplierCLM_apply, fourier_fourierInv_eq, norm_toLp]
  congr 2
  ext ξ
  rw [smulLeftCLM_apply_apply hw]

end SchwartzMap

namespace SchwartzMap

end SchwartzMap
