/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/L2Space.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Inner products of square-integrable functions

The pointwise inner product of two square-integrable functions with values in an inner product
space is integrable. Mathlib states this for elements of `L²` (`MeasureTheory.L2.integrable_inner`);
this file gives the form for functions satisfying `MemLp f 2 μ`, which is how second-moment
hypotheses on random vectors are usually stated, together with the special case of a quadratic
form `⟪B (f x), f x⟫` of a matrix `B` on a Euclidean-valued function. Likewise the weighted
squared norm `V² ‖g‖²` of a square-integrable `g` against an essentially bounded weight `V` is
integrable (`MeasureTheory.MemLp.integrable_sq_mul_norm_sq`), and the squared norm `‖u‖²` of an
element `u` of `L²` is integrable (`MeasureTheory.Lp.integrable_sq_norm`). The `L²` seminorm of
`V • g` is the square root of `∫⁻ V² ‖g‖²` (`TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow`),
so a bound `∫⁻ V² ‖g‖² ≤ K ∫ ‖g‖²` gives `‖V • g‖₂ ≤ √K ‖g‖₂`
(`MeasureTheory.MemLp.eLpNorm_two_smul_le_of_lintegral_le`), and a bound
`∫⁻ W² ‖y‖² ≤ K₀ ∫⁻ W² ‖f‖²` passes to any weight `w` comparable to `W`
(`TauCeti.eLpNorm_two_smul_le_of_lintegral_le_of_sq_le`). The `Lᵖ` seminorm of the pairing
`x ↦ ⟪f x, c⟫` of a function with a constant vector is at most `‖c‖ₑ` times that of `f`
(`MeasureTheory.eLpNorm_inner_const_le`), and for `f ∈ Lᵖ` the same holds for the real norms
(`MeasureTheory.MemLp.toReal_eLpNorm_inner_const_le`).
For counting measure, singleton-supported vectors separate L² functions and determine
continuous linear maps out of L². On a compact space with a finite measure, the L² pairing of an
L² function with a continuous function is an integral
(`MeasureTheory.L2.inner_toLp_continuousMap`), extending Mathlib's `ContinuousMap.inner_toLp`.
For real continuous functions the square of the L² norm is the integral of the square
(`ContinuousMap.norm_toLp_two_sq`), and the integral of a product is bounded in absolute
value by the product of their L² norms (`ContinuousMap.abs_integral_mul_le_norm_toLp_two`).
More generally, the L² pairing of an L² function with the class of any square-integrable
function is the integral of their pointwise inner product (`MeasureTheory.L2.inner_toLp`), also
in the other order for an L² function given by an almost-everywhere representative
(`MeasureTheory.L2.toLp_inner_of_ae_eq`). Integration against a square-integrable real function
`h` is the inner product with `h`, hence Lipschitz on `Lp ℝ 2 μ` with constant `‖h‖₂`
(`MeasureTheory.MemLp.lipschitzWith_integral_mul`). On a finite measure space the pairing of a
constant class `c` with `f` is `⟪c, ∫ f⟫` (`MeasureTheory.L2.inner_const_left`), in the other
order `⟪∫ f, c⟫` (`MeasureTheory.L2.inner_const_right`), and for the scalar constant `1` it
equals `∫ f ∂μ` (`MeasureTheory.L2.inner_const_one`). The zero class pairs to zero with every
function
(`MeasureTheory.Lp.integral_inner_coeFn_zero_left`), and composition with a measure-preserving map
preserves the L² inner product (`MeasureTheory.Lp.inner_compMeasurePreserving`).
An L² function orthogonal to every L² function vanishing outside a measurable set vanishes
almost everywhere on that set (`MeasureTheory.L2.ae_restrict_eq_zero_of_forall_inner_eq_zero`).
The second moment of a finite sum of pairwise orthogonal functions with values in a real inner
product space is the sum of their second moments
(`TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero`), with a scalar specialization
`TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero`. A weak equation
`∫ ⟪y, p⟫ = ∫ ⟪g, η⟫` whose left side differs pointwise from `⟪y, p₀⟫` by `⟪w, η⟫` becomes
`∫ ⟪y, p₀⟫ = ∫ ⟪g - w, η⟫` (`TauCeti.integral_inner_eq_integral_inner_sub_of_inner_eq_add`).
If `‖b‖ ≤ w`, then `|⟪b, g⟫ f| ≤ w ‖g‖ |f|` (`TauCeti.norm_inner_mul_le_of_norm_le`), and
integrating, `-∫ ⟪b, g⟫ f ≤ ∫ w ‖g‖ |f|` (`TauCeti.neg_integral_inner_mul_le`); this bounds the
drift term of the weak form of an elliptic operator. If `W` is square integrable and the operator
field `A` is essentially bounded, then `|∫ ⟪W, A W⟫| ≤ ‖A‖_∞ ∫ ‖W‖²`
(`TauCeti.abs_integral_inner_apply_le`).
The integral of `⟪f x, c⟫` is `⟪∫ f, c⟫` (`integral_inner_left`), the counterpart of Mathlib's
`integral_inner` with the integrand in the left slot, the pairing `∫ ⟪f, g⟫` is conjugate
symmetric (`integral_inner_conj_symm`), and the integral of the Hilbert space
adjoints `(f x)†` of an operator-valued function is `(∫ f)†`
(`ContinuousLinearMap.integral_adjoint`).
Indicators of any countably spanning generating π-system of finite-measure sets have
dense real linear span in L². For initial intervals of a second-countable linear order, a
continuous linear map out of `L²` therefore takes almost everywhere `m`-measurable values
once it does so on the indicators (`TauCeti.aestronglyMeasurable_of_indicatorConstLp_Iic`).

The space `L²` of an open-positive, locally finite measure restricted to a nonempty open subset
of a nontrivial real normed space is infinite-dimensional
(`MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen`), which applies to Lebesgue measure
on a nonempty open subset of `ℝⁿ`, `n ≥ 1`: the indicators of disjoint annuli are linearly
independent (`TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint`).

For a complex inner product space `F` regarded as a real one (`InnerProductSpace.complexToReal`),
the real inner product on `L²(α, F)` is the real part of the complex one
(`MeasureTheory.L2.real_inner_eq_re_inner`), so the real adjoint of a complex-linear operator
on `L²` is its complex adjoint (`MeasureTheory.L2.adjoint_restrictScalars`). For a family of
inner product spaces `G i`, evaluating coordinate `i` of an `L²(α, ℓ²(G))` function is adjoint to
placing an `L²(α, G i)` function in coordinate `i` (`MeasureTheory.L2.inner_evalCLM_compLpL`).

On real `L²`, the squared norm of the positive part, `g ↦ ‖g⁺‖²`, is Fréchet differentiable with
derivative `k ↦ 2 ⟪f⁺, k⟫` at `f` (`MeasureTheory.Lp.hasFDerivAt_norm_posPart_sq`), and so is the
squared norm `g ↦ ‖(g - k)⁺‖²` of the truncation above a level `k ≥ 0`, with derivative
`h ↦ 2 ⟪(f - k)⁺, h⟫` (`MeasureTheory.Lp.hasFDerivAt_norm_posPartAbove_sq`). Truncation
arguments for evolution equations use them to differentiate `‖(u(t) - k)⁺‖²` in time.
-/

public section

open Function MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a complex inner product space `F` with its induced real structure, the real inner product
on `L²(α, F)` is the real part of the complex one. -/
theorem L2.real_inner_eq_re_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f g : Lp F 2 μ) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    inner ℝ f g = Complex.re (inner ℂ f g) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  rw [L2.inner_def, L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) f g)

/-- For complex inner product spaces `F` and `G` with their induced real structures, the adjoint
of a complex-linear operator `L²(α, F) → L²(β, G)` regarded as a real-linear one is its complex
adjoint regarded as a real-linear operator. -/
theorem L2.adjoint_restrictScalars {β F G : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (T : Lp F 2 μ →L[ℂ] Lp G 2 ν) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    letI : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
    ContinuousLinearMap.adjoint (T.restrictScalars ℝ) =
      (ContinuousLinearMap.adjoint T).restrictScalars ℝ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.real_inner_eq_re_inner, L2.real_inner_eq_re_inner,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.adjoint_inner_left]

/-- An L² function orthogonal to every L² function vanishing outside a measurable set `A`
vanishes almost everywhere on `A`: it is orthogonal to its own restriction to `A`. -/
theorem L2.ae_restrict_eq_zero_of_forall_inner_eq_zero {A : Set α} (hA : MeasurableSet A)
    (f : Lp E 2 μ) (h : ∀ φ : Lp E 2 μ, (∀ᵐ x ∂μ, x ∉ A → φ x = 0) → ⟪φ, f⟫_𝕜 = 0) :
    f =ᵐ[μ.restrict A] 0 := by
  have hmem : MemLp (A.indicator f) 2 μ := (Lp.memLp f).indicator hA.nullMeasurableSet
  have hφ : ∀ᵐ x ∂μ, x ∉ A → hmem.toLp (A.indicator f) x = 0 := by
    filter_upwards [hmem.coeFn_toLp] with x hx hxA
    rw [hx, Set.indicator_of_notMem hxA]
  -- The restriction of `f` to `A` is orthogonal to `f`, hence to itself.
  have hself : ⟪hmem.toLp (A.indicator f), hmem.toLp (A.indicator f)⟫_𝕜 = 0 := by
    rw [← h _ hφ, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have h0 := hmem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (inner_self_eq_zero.1 hself))
  rw [Filter.EventuallyEq, ae_restrict_iff' hA]
  filter_upwards [h0] with x hx hxA
  rwa [Set.indicator_of_mem hxA] at hx

end MeasureTheory

namespace TauCeti

open MeasureTheory Finset

end TauCeti

section IntegralInner

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E]

/-- Integration commutes with the inner product against a fixed vector in the right slot:
`∫ ⟪f x, c⟫ = ⟪∫ f, c⟫`. This is `integral_inner` with the integrand in the left slot. -/
theorem integral_inner_left {f : α → E} (hf : Integrable f μ) (c : E) :
    ∫ x, ⟪f x, c⟫_𝕜 ∂μ = ⟪∫ x, f x ∂μ, c⟫_𝕜 := by
  simpa only [innerSLFlip_apply_apply] using
    (innerSLFlip 𝕜 c).integral_comp_commSL RCLike.conj_smul hf

end IntegralInner

namespace TauCeti

open MeasureTheory
open scoped ENNReal

end TauCeti

namespace ContinuousMap

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X]

end ContinuousMap
