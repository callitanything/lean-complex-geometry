/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Composition/Expansion.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.SharpTerm
public import TauCeti.Analysis.Pseudodifferential.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Pseudodifferential.Composition.Leibniz
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The asymptotic expansion of the composition symbol

Let `a` be a symbol of order `m'` with values in `W →L[ℂ] U` and `b` a symbol of order `m` with
values in `V →L[ℂ] W` that vanishes for positions outside a compact set. Their composition symbol
`a # b` (`TauCeti.Symbol.sharp`), whose quantization is `Op(a) ∘ Op(b)`, has the asymptotic
expansion

`a # b ∼ ∑_α (1 / α!) ∂_ξ^α a · D_x^α b`, with `D_x = -i ∂_x`,

meaning that after removing the terms with `|α| < N` the remainder is a symbol of order
`m' + m - N`. The terms are defined in
`TauCeti.Analysis.Pseudodifferential.Composition.SharpTerm`. This file constructs the remainder
and proves its order estimate.

## Main results

* `TauCeti.Symbol.sharpRemainder a b hb N`: the remainder `a # b - ∑_{k < N} sharpTerm a b k`, a
  symbol of order `m' + m - N`.
* `TauCeti.Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`: **the composition expansion**
  `a # b = ∑_{k < N} sharpTerm a b k + sharpRemainder a b hb N`, for every `N`.
* `TauCeti.Symbol.sharp_eq_comp_add_sharpRemainder_one`: in particular `a # b` agrees with the
  pointwise composition `a ∘ b` up to a symbol of order `m' + m - 1`.
* `TauCeti.Symbol.exists_seminorm_sharpRemainder_le`: **seminorm estimates for the remainder**.
  Every seminorm of order `m' + m - N` of `sharpRemainder a b hb N` on a compact set `L` is at most
  a constant times a finite sum of seminorms of `a` on `L` times a finite sum of seminorms of `b` on
  `K`, for all `b` vanishing outside a compact set `K`. So the remainder depends continuously on
  the two symbols in the class of order `m' + m - N`
  (`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`). It satisfies the Leibniz rules
  (`TauCeti.Symbol.spatialDeriv_sharpRemainder`,
  `TauCeti.Symbol.coefficient_frequencyDeriv_sharpRemainder`) and is bilinear
  (`TauCeti.Symbol.add_sharpRemainder`, `TauCeti.Symbol.sharpRemainder_add` and their
  companions). For a family of symbols `a i` with uniformly bounded seminorms the remainders are
  bounded uniformly in `i` (`TauCeti.Symbol.bddAbove_seminorm_sharpRemainder`). Its coefficients
  only depend on those of the two symbols (`TauCeti.Symbol.coefficient_sharpRemainder_congr`).
* `TauCeti.Symbol.sharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero`: **exact composition**. If
  `a(x, ξ)` is a polynomial of degree less than `N` in `ξ`, in the sense that its frequency
  derivatives of order `N` vanish, as for the symbol of a differential operator, then
  `a # b = ∑_{k < N} sharpTerm a b k` with no remainder
  (`TauCeti.Symbol.sharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero`). The coefficient identity is
  `TauCeti.Symbol.coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero`.
* `TauCeti.Symbol.IsUniform.sharpRemainder`: if the estimates for `a` are uniform in the position
  and `b` has compact spatial support, then the estimates for every remainder are uniform in the
  position.
  `TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_sharpRemainder_le` makes the remainder estimates
  uniform over a family of right factors whose composition integrals are uniformly bounded; this
  is what the composition of uniform symbols without compact spatial support uses
  (`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq`).
* `TauCeti.Symbol.isSmoothing_sharp_sub_comp_of_eventuallyEq`: if at every large frequency `ξ`
  and every position `x`, `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant near `x`, then
  `a # b` and `a ∘ b` differ by a smoothing symbol. In particular
  (`TauCeti.Symbol.isSmoothing_sharp_sub_comp`) this holds if `a` vanishes outside `K` and `b`
  does not depend on the position near `K`.
* `TauCeti.Symbol.isAsymptoticSum_sharp`: `a # b ∼ ∑ₖ sharpTerm a b k` as an asymptotic sum
  (`TauCeti.Symbol.IsAsymptoticSum`), so the terms determine `a # b` modulo smoothing symbols.
* `TauCeti.Symbol.coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder`: if the smooth
  functions `ψ` and `χ` have disjoint supports (and the multiplication symbol of `χ` has compact
  spatial support), every term of the expansion of `(ψ a) # χ` vanishes, so `(ψ a) # χ` is the
  remainder `R_N(ψ a, χ)` after `N` terms, for every `N`.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp`: if `a` and `b` both have compact
  spatial support and their values commute pointwise, for instance for scalar symbols, the
  commutator symbol `a # b - b # a` has order `m' + m - 1`.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp_sub_commutator`: **the commutator
  expansion**. In general `a # b - b # a` is
  `[a, b] - i ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{ξⱼ} b ∘ ∂_{xⱼ} a)` up to a symbol of order
  `m' + m - 2`, where `[a, b]` is the pointwise commutator.
* `TauCeti.Symbol.poissonBracket`: the Poisson bracket
  `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` of symbols of orders `m'` and `m` has
  order `m' + m - 1`.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp_add_poissonBracket`: if every value of `a`
  commutes with every value of `b`, for instance if one of them is scalar, then
  `a # b - b # a = -i {a, b}` up to a symbol of order `m' + m - 2`, where
  `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` is the Poisson bracket.
* `TauCeti.ClassicalSymbol.exists_sharp_sub_cutoffSymbol_principal_comp`: **the principal symbol
  of a composition**. For classical `a` and `b`, the symbol `a # b` differs from the cut-off
  composition `χ(ξ) (σ(a) ∘ σ(b))` of the principal symbols by a symbol of order `m' + m - 1`.

The spaces `W` and `U` are complete: `U` for the Bochner integral defining `a # b`, which is zero
by convention otherwise, and `W` for the Fourier inversion of `b̂` that identifies the `t = 0`
member of the interpolating family below with `a ∘ b`.

## Proof outline

Interpolate between the pointwise composition and the composition symbol by the family

`(a #_t b)(x, ξ) = ∫ exp(2πi ⟪η, x⟫) a(x, ξ + 2π t η) ∘ b̂(η, ξ) dη`, `t ∈ [0, 1]`,

so that `a #_1 b = a # b`, and `a #_0 b = a ∘ b` by Fourier inversion. Differentiating under the
integral sign, and using `2π ηⱼ b̂ = -i (∂_{xⱼ} b)^`,
`d/dt (a #_t b) = -i ∑ⱼ (∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. The recursion defining `sharpTerm` is the
matching identity for the polynomial `∑_{k < N} t^k sharpTerm a b k`. So the derivative of the
remainder `a #_t b - ∑_{k < N + 1} t^k sharpTerm a b k` is `-i` times the sum over `j` of the
remainders with `N` terms of `(∂_{ξⱼ} a, ∂_{xⱼ} b)`, and this remainder vanishes at `t = 0`.
When the frequency derivatives of `a` of order `N` vanish, the same recursion shows that the
remainder with `N` terms vanishes identically, so the expansion is then exact.
By induction on `N` and the mean value inequality on `[0, 1]`, the remainder is bounded by
`C ⟨ξ⟩ ^ (m' + m - N)`, locally uniformly in the position, and uniformly if the estimates of `a`
are: each step lowers the order of `a` by one. The base case is the bound
`‖a #_t b‖ ≤ C ⟨ξ⟩ ^ (m' + m)`, uniform for `|t| ≤ 2` by Peetre's inequality and the rapid decay
of `b̂` (`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_integral_sharpIntegrand_le`, for the
integrand `TauCeti.Symbol.sharpIntegrand a b (2πt)` of `a #_t b`). The induction only uses this
base bound, so a base bound uniform over a family of right factors `b` gives remainder estimates
uniform over the family.

The derivative estimates follow from the Leibniz rules, which hold for `a # b` and for each
`sharpTerm`: a position or frequency derivative of the remainder is the sum of the remainders
with the derivative on `a` or on `b`, and a frequency derivative lowers the order of one factor.
An induction on the number of derivatives then gives every symbol estimate of order
`m' + m - N` (`TauCeti.Symbol.exists_norm_mixedDeriv_le_of_leibniz`).
Tracking the constants through the same induction, starting from the bound of the integrals of
the shifted integrand by seminorms of `a` and `b`
(`TauCeti.Symbol.exists_norm_integral_sharpIntegrand_le_seminorm`), makes the constant of the
remainder estimate a product of finite sums of seminorms of `a` and of `b`, and
`TauCeti.Symbol.exists_seminorm_le_of_leibniz` carries this through the derivatives.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset
open TopologicalSpace (Compacts)
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The interpolating family `a #_t b` -/

section Scaled

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a b) in
/-- The family `(a #_t b)(x, ξ) = ∫ exp(2πi ⟪η, x⟫) a(x, ξ + 2π t η) ∘ b̂(η, ξ) dη` interpolating
between the pointwise composition (`t = 0`) and the composition symbol (`t = 1`). -/
private def scaledSharp (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  ∫ η, sharpIntegrand a b (t * (2 * π)) (x, ξ) η

/-- The frequency shifts `2π t η` of the family with `|t| ≤ 2` are at most `4π ‖η‖`. -/
private theorem abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

/-- At `t = 1` the family is the composition symbol. -/
private theorem scaledSharp_one (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 1 x ξ = (a.sharp b hb).coefficient (x, ξ) := by
  simp only [scaledSharp, sharpIntegrand_apply, one_mul, coefficient_sharp]

/-- At `t = 0` the family is the pointwise composition, by Fourier inversion. -/
private theorem scaledSharp_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 0 x ξ = (a.coefficient (x, ξ)).comp (b.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ b.coefficient (y, ξ)
  set φ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := hb.sliceSchwartz ξ
  have hfS : ⇑φ = f := hb.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hb.integrable_fourier_slice ξ
  have hinv : 𝓕⁻ (𝓕 f) = f := hb.fourierInv_fourier_slice ξ
  have hint' : Integrable fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η :=
    hint.norm.mono' ((by fun_prop : Continuous fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ)).smul
      (hFS ▸ (𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).continuous)).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
  calc scaledSharp a b 0 x ξ
      = ∫ η, ContinuousLinearMap.compL ℂ V W U (a.coefficient (x, ξ))
          ((𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η) := by
        simp only [scaledSharp, sharpIntegrand_apply, zero_mul, zero_smul, add_zero, map_smul,
          ContinuousLinearMap.compL_apply, f]
    _ = (a.coefficient (x, ξ)).comp (𝓕⁻ (𝓕 f) x) := by
        rw [ContinuousLinearMap.integral_comp_comm _ hint', Real.fourierInv_eq,
          ContinuousLinearMap.compL_apply]
        simp only [Circle.smul_def]
    _ = _ := by rw [hinv]

/-- **Differentiation in the parameter** of the integrand: since `2π ηⱼ b̂ = -i (∂_{xⱼ} b)^`,
`d/dt` of the integrand of `a #_t b` is `-i ∑ⱼ` the integrand of `(∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. -/
private theorem hasDerivAt_sharpIntegrand (hb : b.HasCompactSpatialSupport) (t : ℝ)
    (x ξ η : CoordinateSpace n) :
    HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η)
      (∑ j, (-Complex.I) •
        sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η) t := by
  set c : CoordinateSpace n := (2 * π) • η
  set B := 𝓕 (fun y ↦ b.coefficient (y, ξ)) η
  set Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  set g : CoordinateSpace n → W →L[ℂ] U := fun ζ ↦ a.coefficient (x, ζ)
  have hg : HasFDerivAt g (fderiv ℝ g (ξ + (t * (2 * π)) • η)) (ξ + (t * (2 * π)) • η) :=
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
      _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ ξ + (t * (2 * π)) • η) c t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const η).const_add ξ
  have h := ((Φ.flip B).hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t hl)).const_smul
    (𝐞 ⟪η, x⟫ : ℂ)
  have hgj (j : Fin n) (ζ : CoordinateSpace n) : fderiv ℝ g ζ (EuclideanSpace.single j 1) =
      (frequencyDeriv j a).coefficient (x, ζ) := by
    rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [sharpIntegrand_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.compL_apply, Φ, g, B]
  rw [ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ g (ξ + (t * (2 * π)) • η)) c, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sharpIntegrand_apply, hb.fourier_spatialDeriv_slice, hgj, map_smul, Φ, c, B,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_smul, PiLp.smul_apply, smul_smul, EuclideanSpace.inner_single_right,
    ← Complex.coe_smul]
  rw [smul_apply, ContinuousLinearMap.compL_apply, smul_smul]
  congr 1
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  push_cast
  linear_combination (↑(𝐞 ⟪η, x⟫) * 2 * ↑π * ↑(η.ofLp j) : ℂ) * Complex.I_sq

/-- **Differentiation in the parameter** under the integral sign:
`d/dt (a #_t b) = -i ∑ⱼ (∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. -/
private theorem hasDerivAt_scaledSharp (hb : b.HasCompactSpatialSupport) {t₀ : ℝ} (ht₀ : |t₀| ≤ 1)
    (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledSharp a b t x ξ)
      (∑ j, (-Complex.I) • scaledSharp (frequencyDeriv j a) (spatialDeriv j b) t₀ x ξ) t₀ := by
  choose C _ hC using fun j ↦ (hb.spatialDeriv j).exists_norm_sharpIntegrand_le
    ((frequencyDeriv j a).exists_bound_coefficient {x} isCompact_singleton) ((n : ℝ) + 1)
    (R := 4 * π) (by linarith [Real.two_le_pi])
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] U := fun t η ↦
    ∑ j, (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η
  set bound : CoordinateSpace n → ℝ := fun η ↦
    (∑ j, C j * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2)) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hint (j : Fin n) : Integrable fun η ↦ (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t₀ * (2 * π)) (x, ξ) η :=
    ((hb.spatialDeriv j).integrable_sharpIntegrand _ _).fun_smul _
  have hcont {m₁ m₂ : ℝ} (a' : Symbol n W U m₁) {b' : Symbol n V W m₂}
      (hb' : b'.HasCompactSpatialSupport) (s : ℝ) :
      Continuous (sharpIntegrand a' b' s (x, ξ)) :=
    Continuous.comp (g := fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      sharpIntegrand a' b' s q.1 q.2) (f := fun η ↦ ((x, ξ), η))
      (hb'.continuous_sharpIntegrand s) (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (sharpIntegrand a b (t * (2 * π)) (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    .of_forall fun t ↦ (hcont a hb _).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) (volume : Measure (CoordinateSpace n)) :=
    (continuous_finsetSum _ fun j _ ↦
      (hcont _ (hb.spatialDeriv j) _).const_smul (-Complex.I)).aestronglyMeasurable
  have hbound : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t η‖ ≤ bound η := .of_forall fun η t ht ↦ by
    simp only [F', bound, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x rfl ξ η
  have hdiff : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η) (F' t η) t :=
    .of_forall fun η t _ ↦ hasDerivAt_sharpIntegrand hb t x ξ η
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ one_pos) hmeas (hb.integrable_sharpIntegrand _ _) hF'meas
    hbound (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul _) hdiff
  refine h.congr_deriv ?_
  simp only [F']
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp only [integral_smul, scaledSharp]

end Scaled

/-! ### The remainder of the expansion along the family -/

section Remainder

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a b) in
/-- The remainder `a #_t b - ∑_{k < N} t^k sharpTerm a b k` of the expansion along the
interpolating family. -/
private def remainderAt (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  scaledSharp a b t x ξ - ∑ k ∈ range N, t ^ k • (a.sharpTerm b k).coefficient (x, ξ)

/-- With no terms subtracted, the remainder is the shifted composition integral. -/
private theorem remainderAt_zero_eq_integral (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a b 0 t x ξ = ∫ η, sharpIntegrand a b (t * (2 * π)) (x, ξ) η := by
  simp [remainderAt, scaledSharp]

/-- The derivative of the polynomial part `∑_{k < N + 1} t^k sharpTerm a b k` is given by the
recursion defining `sharpTerm`. -/
private theorem hasDerivAt_sum_pow_smul_sharpTerm (N : ℕ) (a : Symbol n W U m')
    (b : Symbol n V W m) (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.sharpTerm b k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.sharpTerm b k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_sharpTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The derivative in `t` of the remainder with `N + 1` terms is `-i ∑ⱼ` the remainders with `N`
terms of `(∂_{ξⱼ} a, ∂_{xⱼ} b)`. -/
private theorem hasDerivAt_remainderAt (hb : b.HasCompactSpatialSupport) (N : ℕ) {t : ℝ}
    (ht : |t| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a b (N + 1) t x ξ)
      ((-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a) (spatialDeriv j b) N t x ξ) t := by
  refine ((hasDerivAt_scaledSharp (a := a) hb ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_sharpTerm N a b x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

/-- The remainder vanishes at `t = 0`. -/
private theorem remainderAt_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (N : ℕ) (x ξ : CoordinateSpace n) :
    remainderAt a b (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledSharp_zero hb, Finset.sum_range_succ']
  simp

/-- The inductive step of the remainder estimates: a bound `D j` for the remainders with `N` terms
of `(∂_{ξⱼ} a, ∂_{xⱼ} b)` along `t ∈ [0, 1]` gives the bound `∑ⱼ D j` for the remainder with
`N + 1` terms, by the mean value inequality, since it vanishes at `t = 0`. -/
private theorem norm_remainderAt_succ_le [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) {N : ℕ} {x ξ : CoordinateSpace n} {D : Fin n → ℝ}
    (hD : ∀ j, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ‖remainderAt (frequencyDeriv j a) (spatialDeriv j b) N σ x ξ‖ ≤ D j)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖remainderAt a b (N + 1) τ x ξ‖ ≤ ∑ j, D j := by
  have hbound : ∀ σ ∈ Set.Ico (0 : ℝ) 1,
      ‖(-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a) (spatialDeriv j b) N σ x ξ‖ ≤
        ∑ j, D j := by
    intro σ hσ
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hD j σ (Set.Ico_subset_Icc_self hσ))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun σ hσ ↦ (hasDerivAt_remainderAt hb N
      (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩) x ξ).hasDerivWithinAt) hbound τ hτ
  rw [remainderAt_zero hb, sub_zero, sub_zero] at hmv
  have hD0 : 0 ≤ ∑ j, D j :=
    Finset.sum_nonneg fun j _ ↦ (norm_nonneg _).trans (hD j 0 ⟨le_rfl, zero_le_one⟩)
  exact hmv.trans (mul_le_of_le_one_right hD0 hτ.2)

/-- **The remainder estimate.** `‖a #_t b - ∑_{k < N} t^k sharpTerm a b k‖ ≤ C ⟨ξ⟩ ^ (m' + m - N)`,
uniformly for `t ∈ [0, 1]`, positions in a set `K` and the members `b i` of a family of symbols
with compact spatial support, provided `‖∫ sharpIntegrand a (b i) s (x, ξ) η dη‖ ≤ C ⟨ξ⟩ ^ (m' + m)`
for `|s| ≤ 4π`, uniformly in the same way, for every symbol `a` satisfying a predicate `P` and
every family `b` satisfying a predicate `Q`. Here `P` is stable under frequency derivatives and
`Q` under position derivatives: each step of the induction moves one derivative onto each factor.
-/
private theorem exists_norm_remainderAt_le [CompleteSpace W] [CompleteSpace U] {ι : Type*}
    (P : ∀ {m' : ℝ}, Symbol n W U m' → Prop)
    (hPfrequency : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (frequencyDeriv j a))
    (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
    (hQ : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ i, (b i).HasCompactSpatialSupport)
    (hQspatial : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ j, Q fun i ↦ spatialDeriv j (b i))
    {K : Set (CoordinateSpace n)}
    (hPQ : ∀ {m m' : ℝ} {a : Symbol n W U m'} {b : ι → Symbol n V W m}, P a → Q b →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
        ‖∫ η, sharpIntegrand a (b i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))
    (N : ℕ) :
    ∀ {m m' : ℝ} {a : Symbol n W U m'}, P a → ∀ {b : ι → Symbol n V W m}, Q b →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ,
        ‖remainderAt a (b i) N t x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  induction N with
  | zero =>
    intro m m' a ha b hb
    obtain ⟨C, hC0, hC⟩ := hPQ ha hb
    refine ⟨C, hC0, fun i t ht x hx ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [remainderAt_zero_eq_integral, Nat.cast_zero, sub_zero]
    exact hC i _ (abs_mul_two_pi_le ht2) x hx ξ
  | succ N ih =>
    intro m m' a ha b hb
    choose C hC0 hC using fun j ↦ ih (hPfrequency ha j) (hQspatial hb j)
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun i t ht x hx ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1
      push_cast
      ring
    rw [Finset.sum_mul]
    exact norm_remainderAt_succ_le (hQ hb i)
      (fun j σ hσ ↦ (hC j i σ hσ x hx ξ).trans_eq (congrArg _ hw)) ht

end Remainder

/-! ### The remainder symbol -/

section Symbol

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a) in
/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k`, as a symbol of order `m' + m`. -/
private def remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ) : Symbol n V U (m' + m) :=
  a.sharp b hb - ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k)

private theorem coefficient_remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (x ξ : CoordinateSpace n) :
    (remainderSymbol a hb N).coefficient (x, ξ) = remainderAt a b N 1 x ξ := by
  simp [remainderSymbol, remainderAt, scaledSharp_one hb]

private theorem spatialDeriv_remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (j : Fin n) :
    spatialDeriv j (remainderSymbol a hb N) =
      remainderSymbol (spatialDeriv j a) hb N + remainderSymbol a (hb.spatialDeriv j) N := by
  simp only [remainderSymbol, map_sub, map_sum, spatialDeriv_sharp, spatialDeriv_inclusion,
    spatialDeriv_sharpTerm, map_add, Finset.sum_add_distrib]
  abel

private theorem coefficient_frequencyDeriv_remainderSymbol (hb : b.HasCompactSpatialSupport)
    (N : ℕ) (j : Fin n) :
    (frequencyDeriv j (remainderSymbol a hb N)).coefficient =
      (remainderSymbol (frequencyDeriv j a) hb N).coefficient +
        (remainderSymbol a (hb.frequencyDeriv j) N).coefficient := by
  funext ⟨x, ξ⟩
  simp only [remainderSymbol, map_sub, map_sum, coefficient_sub, coefficient_sum,
    frequencyDeriv_inclusion, coefficient_inclusion, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, coefficient_frequencyDeriv_sharp, coefficient_frequencyDeriv_sharpTerm,
    Finset.sum_add_distrib]
  abel

section Bounds

variable {ι : Type*} (P : ∀ {m' : ℝ}, Symbol n W U m' → Prop)
  (hPspatial : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (spatialDeriv j a))
  (hPfrequency : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (frequencyDeriv j a))
  (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
  (hQ : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c → ∀ i, (c i).HasCompactSpatialSupport)
  (hQspatial : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c → ∀ j, Q fun i ↦ spatialDeriv j (c i))
  (hQfrequency : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c →
    ∀ j, Q fun i ↦ frequencyDeriv j (c i))
  {K : Set (CoordinateSpace n)}
  (hPQ : ∀ {m m' : ℝ} {a : Symbol n W U m'} {c : ι → Symbol n V W m}, P a → Q c →
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
      ‖∫ η, sharpIntegrand a (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))

include hPfrequency hQspatial hPQ in
/-- The remainders for the members of a family `c` are bounded by `C ⟨ξ⟩ ^ (m' + m - N)` for
positions in `K`, uniformly in the family, under the hypotheses of `exists_norm_remainderAt_le`. -/
private theorem exists_norm_coefficient_remainderSymbol_le [CompleteSpace W] [CompleteSpace U]
    (ha : P a) {c : ι → Symbol n V W m} (hc : Q c) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ, ‖(remainderSymbol a (hQ hc i) N).coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_remainderAt_le P hPfrequency Q hQ hQspatial hPQ N ha hc
  refine ⟨C, hC0, fun i x hx ξ ↦ ?_⟩
  simpa [coefficient_remainderSymbol] using hC i 1 ⟨zero_le_one, le_rfl⟩ x hx ξ

include hPspatial hPfrequency hQspatial hQfrequency hPQ in
/-- The symbol estimates of order `m' + m - N` for the remainders, uniformly in the family, from
the Leibniz rules: each derivative falls on one of the two symbols, and a frequency derivative
lowers the order of that symbol by one. -/
private theorem exists_bound_remainderSymbol [CompleteSpace W] [CompleteSpace U]
    (ha : P a) {c : ι → Symbol n V W m} (hc : Q c) (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (remainderSymbol a (hQ hc i) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  exists_norm_mixedDeriv_le_of_leibniz N P hPspatial hPfrequency Q hQspatial hQfrequency
    (fun a _ hc i ↦ (remainderSymbol a (hQ hc i) N).coefficient)
    (fun a _ hc i ↦ (remainderSymbol a (hQ hc i) N).contDiff_coefficient)
    (fun a _ hc j i x ξ ↦ by
      rw [← coefficient_spatialDeriv, spatialDeriv_remainderSymbol, coefficient_add, Pi.add_apply])
    (fun a _ hc j i x ξ ↦ by
      rw [← coefficient_frequencyDeriv, coefficient_frequencyDeriv_remainderSymbol, Pi.add_apply])
    (fun _ ha _ hc ↦
      exists_norm_coefficient_remainderSymbol_le P hPfrequency Q hQ hQspatial hPQ ha hc N)
    a ha hc α β

end Bounds

/-- For a single symbol `b` with compact spatial support, the integrals of the shifted
composition integrand satisfy the bound required by `exists_bound_remainderSymbol`, for the unit
family `fun _ ↦ b`. -/
private theorem exists_norm_integral_sharpIntegrand_le_unit {K : Set (CoordinateSpace n)}
    (ha : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m' / 2))
    {c : Unit → Symbol n V W m} (hc : (c ()).HasCompactSpatialSupport) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
      ‖∫ η, sharpIntegrand a (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) :=
  (hc.exists_norm_integral_sharpIntegrand_le ha (by linarith [Real.two_le_pi])).imp
    fun _ hC ↦ ⟨hC.1, fun _ ↦ hC.2⟩

variable [CompleteSpace W] [CompleteSpace U]

variable (a b) in
/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k` of the composition expansion after `N`
terms, a symbol of order `m' + m - N` (`sharp_eq_sum_sharpTerm_add_sharpRemainder`). -/
def sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) : Symbol n V U (m' + m - N) where
  coefficient := (remainderSymbol a hb N).coefficient
  contDiff_coefficient := (remainderSymbol a hb N).contDiff_coefficient
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_remainderSymbol (ι := Unit) (a := a) (fun _ ↦ True)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun c ↦ (c ()).HasCompactSpatialSupport)
      (fun hc _ ↦ hc) (fun hc j ↦ hc.spatialDeriv j) (fun hc j ↦ hc.frequencyDeriv j)
      (fun {_ _ a} _ _ hc ↦ exists_norm_integral_sharpIntegrand_le_unit
        (a.exists_bound_coefficient K hK) hc) trivial (c := fun _ ↦ b) hb N α β
    exact ⟨C, hC0, hC ()⟩

@[simp]
theorem coefficient_sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    (a.sharpRemainder b hb N).coefficient =
      (a.sharp b hb).coefficient - ∑ k ∈ range N, (a.sharpTerm b k).coefficient := by
  simp [sharpRemainder, remainderSymbol]

/-! #### Bilinearity of the remainder -/

/-! #### Seminorm estimates for the remainder -/

/-- The composition symbol `a # b` is the pointwise composition `a ∘ b` up to a symbol of order
`m' + m - 1`. -/
theorem sharp_eq_comp_add_sharpRemainder_one (hb : b.HasCompactSpatialSupport) :
    a.sharp b hb = a.comp b + inclusion (by simp) (a.sharpRemainder b hb 1) := by
  ext1
  funext p
  simp

/-- **Microlocality of the composition symbol.** Let `b` have compact spatial support. If at every
`(x, ξ)` with `‖ξ‖ ≥ R` either `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant near `x`,
then `a # b` agrees with the pointwise composition `a ∘ b` up to a smoothing symbol: all the
correction terms of the composition expansion vanish at large frequencies. -/
theorem isSmoothing_sharp_sub_comp_of_eventuallyEq (hb : b.HasCompactSpatialSupport) (R : ℝ)
    (h : ∀ x ξ, R ≤ ‖ξ‖ →
      (fun η ↦ a.coefficient (x, η)) =ᶠ[𝓝 ξ] (fun _ ↦ a.coefficient (x, ξ)) ∨
        (fun y ↦ b.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ b.coefficient (x, ξ)) :
    (a.sharp b hb - a.comp b).IsSmoothing := by
  rw [isSmoothing_iff]
  intro m''
  obtain ⟨N, hN⟩ := exists_nat_ge (m' + m - m'')
  -- `a # b - a ∘ b` is the remainder after `N + 1` terms plus the correction terms of index
  -- `1, …, N`, and the latter vanish at frequencies of norm at least `R`.
  set S := ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg (k + 1)))
    (a.sharpTerm b (k + 1))
  have hS : S.IsSmoothing := isSmoothing_of_coefficient_eq_zero R fun x ξ hξ ↦ by
    simp [S, coefficient_sum, coefficient_sharpTerm_eq_zero_of_eventuallyEq (h x ξ hξ)]
  obtain ⟨s, hs⟩ := isSmoothing_iff.1 hS m''
  refine ⟨inclusion (by push_cast; linarith) (a.sharpRemainder b hb (N + 1)) + s, ?_⟩
  rw [coefficient_add, coefficient_inclusion, coefficient_sharpRemainder, hs,
    Finset.sum_range_succ', coefficient_sub]
  funext p
  simp only [S, coefficient_sum, coefficient_inclusion, coefficient_sharpTerm_zero, Pi.sub_apply,
    Pi.add_apply, Finset.sum_apply, coefficient_comp]
  abel

/-- **Locality of the composition symbol.** Let `b` have compact spatial support. If `a` vanishes
at positions outside `K` and `b` does not depend on the position near each point of `K`, for
instance if `b` is the symbol of multiplication by a compactly supported smooth function equal to
`1` on a neighbourhood of `K`, then `a # b` agrees with the pointwise composition `a ∘ b` up to a
smoothing symbol. -/
theorem isSmoothing_sharp_sub_comp (hb : b.HasCompactSpatialSupport)
    {K : Set (CoordinateSpace n)} (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0)
    (hbK : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ ξ, b.coefficient (y, ξ) = b.coefficient (x, ξ)) :
    (a.sharp b hb - a.comp b).IsSmoothing :=
  isSmoothing_sharp_sub_comp_of_eventuallyEq hb 0 fun x ξ _ ↦ by
    by_cases hx : x ∈ K
    · exact Or.inr ((hbK x hx).mono fun y hy ↦ hy ξ)
    · exact Or.inl (Filter.Eventually.of_forall fun η ↦ by simp [haK x hx])

/-- The composition symbol is an asymptotic sum `a # b ∼ ∑ₖ sharpTerm a b k` of the terms of the
expansion, of orders `m' + m - k`. In particular it is determined by the terms modulo smoothing
symbols (`TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`). -/
theorem isAsymptoticSum_sharp (hb : b.HasCompactSpatialSupport) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (inclusion (by simp) (a.sharp b hb))
      (a.sharpTerm b) :=
  isAsymptoticSum_iff.2 fun N ↦ ⟨a.sharpRemainder b hb N, by simp⟩

section SeparatedSupports

variable [CompleteSpace V] {ψ χ : CoordinateSpace n → ℂ}

end SeparatedSupports

end Symbol

/-! ### The Poisson bracket -/

section PoissonBracket

variable (a : Symbol n W U m') (b : Symbol n V W m)

end PoissonBracket

/-! ### Commutators -/

section Commutator

variable [CompleteSpace V]

end Commutator

end Symbol

/-! ### The principal symbol of a composition -/

namespace ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] [CompleteSpace U]

end ClassicalSymbol

end TauCeti
