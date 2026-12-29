/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fourier/AddCircle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.LinearAlgebra.DFinsupp

import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Fourier.Monomial
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
public import TauCeti.MeasureTheory.Function.Lp.Indicator
import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Group.Prod

/-!
# The continuous characters of the circle are the Fourier monomials

Mathlib's `fourier n : C(AddCircle T, ℂ)` is developed as a family of `L²` monomials: the lemmas
about it record how it behaves in the *index* `n` (`fourier_add`, `fourier_neg`) and what it
contributes to the Fourier basis. Read the other way, as a family of *characters* of the group
`AddCircle T` indexed by `n`, the two facts a representation-theoretic consumer needs are that the
family is **faithful** (distinct indices give distinct characters, so the corresponding
one-dimensional representations are pairwise inequivalent) and that it is **exhaustive** (there are
no other continuous characters). This file proves both, and packages them as an isomorphism of
groups between `Multiplicative ℤ` and the Pontryagin dual of the circle group.

Both halves need the period to be nondegenerate, and they need it to differing extents.
Faithfulness holds as soon as `T ≠ 0`, and that hypothesis is carried explicitly. Exhaustiveness
rests on Mathlib's Fourier analysis on `AddCircle T`, which is set up under `[Fact (0 < T)]`, so
that instance is assumed for the classification results and for the isomorphism of groups.

Faithfulness is elementary: two monomials already differ at the point `T / 2 / (m - n)`.
Exhaustiveness is where analysis enters. A continuous character `χ` is in particular a nonzero
continuous function, so some Fourier coefficient `fourierCoeff χ n` is nonzero — that is Mathlib's
`fourierBasis`, a Hilbert basis of `L²`, together with the injectivity of the map
`C(AddCircle T, ℂ) → L²`. Translating that coefficient by `y` and using that both `fourier (-n)`
and `χ` turn a sum into a product rewrites `fourierCoeff χ n` as
`fourier (-n) y * χ y * fourierCoeff χ n`, whence `fourier (-n) y * χ y = 1`, and therefore
`χ y = fourier n y`.

Nothing here assumes that `χ` takes values in the unit circle: on a compact group that is
automatic, and here it comes out as a corollary, since a continuous character *is* a Fourier
monomial.

`TauCeti/RepresentationTheory/Compact/Circle.lean` reads this classification for the circle group
`Multiplicative (AddCircle T)` with `[Fact (0 < T)]`, where the group is compact and the statement
becomes that the continuous representations of the circle on `ℂ` are exactly the Fourier ones.

## Main definitions

* `TauCeti.fourierAddChar`: the `n`-th Fourier monomial as a bundled additive character
  `AddChar (AddCircle T) ℂ`.
* `TauCeti.fourierPontryaginDual`: the `n`-th Fourier monomial as an element of the Pontryagin dual
  `PontryaginDual (Multiplicative (AddCircle T))` of the circle group, i.e. as a continuous
  homomorphism to the unit circle.
* `TauCeti.fourierPontryaginDualEquiv`: the resulting isomorphism of groups between
  `Multiplicative ℤ` and that Pontryagin dual.

## Main statements

* `TauCeti.fourier_injective`: `n ↦ fourier n` is injective, so distinct indices give distinct
  characters.
* `TauCeti.linearIndependent_fourier`: the Fourier monomials are linearly independent functions
  on `AddCircle T`.
* `TauCeti.injective_exp_intCast_mul_mul_I`: the same at period `2π`, read on the real line:
  `ℓ ↦ (θ ↦ e^{iℓθ})` is injective.
* `TauCeti.fourier_apply_ne_zero`, `TauCeti.fourier_neg_mul_fourier`: the monomials vanish
  nowhere, and `fourier (-n)` is the pointwise inverse of `fourier n`.
* `TauCeti.star_fourier_mul_fourier`: `fourier n` is unitary in `C(AddCircle T, ℂ)`.
* `TauCeti.fourier_coe_apply_eq_cos_add_sin`, `TauCeti.fourier_neg_coe_apply_eq_cos_sub_sin`: the
  harmonics `fourier (±n)` evaluated at a real point, in terms of the cosine and sine of
  `2π n t / T`.
* `TauCeti.fourier_apply_eq_coe_toCircle_zpow`: `fourier n` is the `n`-th power of the point of
  the unit circle, and `TauCeti.coe_toCircle_coe_eq_circleMap` identifies that point with
  `circleMap 0 1 θ` for the period `2π`.
* `TauCeti.mem_span_fourier_iff_exists_polynomial`: the trigonometric polynomials on
  `AddCircle T` are exactly the functions `x ↦ fourier (-N) x * P.eval (fourier 1 x)`.
* `ContinuousMap.eNorm_sub_sum_fourierCoeff_smul_fourier_le_tsum_compl`: the uniform error
  of a finite Fourier sum is bounded by the sum of the extended norms of the omitted coefficients.
* `ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero`: a continuous function on the circle is
  the zero function exactly when all of its Fourier coefficients vanish.
* `AddChar.exists_fourierAddChar_eq`: **every continuous additive character of the circle is a
  Fourier monomial.**
* `AddChar.norm_apply_eq_one_of_continuous`: consequently a continuous additive character of the
  circle takes values of modulus one.
* `ContinuousMonoidHom.existsUnique_circle_eq_zpow`: every continuous character of the
  multiplicative unit circle is a unique integer power.
* `ContinuousMonoidHom.exists_eq_comp_id_pow_iff`: a character of the circle factors through
  `z ↦ zⁿ` exactly when its exponent is divisible by `n`.
* `TauCeti.fourierModeLp`, `TauCeti.coeFn_fourierModeLp`, `TauCeti.norm_fourierModeLp`: the
  vector-valued Fourier modes, with the norm of their amplitude.
* `TauCeti.fourierCoeffCLM`: Fourier coefficients as bounded maps on Bochner `Lᵖ` with
  Banach fibre.
* `TauCeti.dense_span_fourierModeLp`: vector-valued Fourier polynomials are dense for
  `1 ≤ p < ∞`, even without completeness of the fibre.
* `ContinuousLinearMap.norm_le_iff_fourierModeLp`: polynomial tests determine the norm
  of any bounded operator from circle `Lᵖ`, for `1 ≤ p < ∞`.
* `TauCeti.norm_fourierLp`, `TauCeti.fourierLp_smul_fourierLp`, `TauCeti.star_fourierLp`: norm,
  multiplication, and conjugation of `Lᵖ` Fourier monomials.
* `TauCeti.inner_fourierBasis_left`, `TauCeti.innerSL_fourierBasis_apply`: taking the inner product
  with the `n`-th Fourier basis vector in the first slot gives the `n`-th Fourier coefficient.
* `TauCeti.fourierCoeff_fourierBasis_projection`, `TauCeti.fourierBasis_projection_fourierLp`:
  projection onto a set of Fourier modes restricts the coefficients and modes to that set.
* `TauCeti.fourierCoeff_smul_fourierBasis`: multiplying the `L²` Fourier mode `e_m` by an
  essentially bounded function `a` shifts the Fourier coefficients of `a` by `m`.
* `TauCeti.fourierCoeff_fourierLp_smul`: multiplying an `Lᵖ` function by the monomial `e_n`
  shifts its Fourier coefficients by `n`.
* `TauCeti.fourierCoeff_star`, `MeasureTheory.Lp.fourierCoeff_star`: in a complex normed star
  module, the Fourier coefficients of `star f` are `star` of the reflected coefficients of `f`.
* `TauCeti.fourierCoeff_fourierLp`: the Fourier coefficients of the `Lᵖ` monomial `e_n` are `1`
  at `n` and `0` elsewhere.
* `TauCeti.fourierCoeff_sub`: the Fourier coefficients of a difference of integrable functions.
* `TauCeti.fourierCoeff_eq_zero_of_not_integrable`, `TauCeti.eNorm_fourierCoeff_le_eLpNorm_one`,
  `TauCeti.eLpNorm_fourierCoeff_top_le`: the Fourier coefficients of a non-integrable function
  vanish, and each coefficient is bounded by the `L¹` norm, so `‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}`.
* `TauCeti.continuous_sum_fourier_smul`, `TauCeti.fourierCoeff_sum_fourier_smul`,
  `TauCeti.eLpNorm_sum_fourier_smul_top_le`: a trigonometric polynomial `∑_{n ∈ s} c n e_n` is
  continuous, with Fourier coefficients `c` on `s` and `0` elsewhere, and its `L^∞` norm is at
  most the `ℓ¹` norm of `c`.
* `Finset.eLpNorm_sum_fourier_add_smul`: modulation preserves the `Lᵖ` seminorm of a
  vector-valued trigonometric polynomial. Uniform symmetric partial-sum bounds also bound its
  nonpositive-frequency projection
  (`TauCeti.eLpNorm_sum_fourier_nonpos_smul_le_of_symmetric_bound`).
* `MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq`: **Parseval's identity**
  `‖f̂‖_{ℓ²(ℤ)} = ‖f‖_{L²}` for the counting measure on `ℤ`.
* `TauCeti.fourierCoeff_fourier_mul_conj`: twisting by `fourier k` and conjugating sends the
  `n`-th Fourier coefficient to the conjugate of the `(k - n)`-th one.
* `TauCeti.fourierCoeff_comp_neg`: circle reflection reverses Fourier indices, including
  the native `Lᵖ` pullback form `MeasureTheory.Lp.fourierCoeff_compMeasurePreserving_neg`.
* `TauCeti.fourierCoeff_comp_add_right`: translation by `θ` multiplies the `n`-th Fourier
  coefficient by `fourier n θ`; at the half period `fourier n (T / 2) = (-1) ^ n`
  (`TauCeti.fourier_coe_half_period`).
* `AddCircle.compMeasurePreserving_add_right_fourierLp`: translating the `Lᵖ` mode `e_n` by `a`
  multiplies it by `fourier n a`.
* `ContinuousLinearMap.fourierCoeff_comp`, `ContinuousLinearMap.fourierCoeff_compLpL`: Fourier
  coefficients commute with continuous linear maps on integrable and `Lᵖ` functions.
* `MeasureTheory.Integrable.fourierCoeff_piLp_apply`, `MeasureTheory.Lp.fourierCoeff_piLp_apply`:
  the `i`-th coordinate of the `n`-th Fourier coefficient of an integrable or `Lᵖ` `PiLp`-valued
  circle function is the `n`-th Fourier coefficient of its `i`-th coordinate.
* `Function.Periodic.intervalIntegrable_fourier_smul_lift`,
  `ContinuousLinearMap.integral_smul_sub_haarAddCircle_comp`,
  `TauCeti.integral_fourier_smul_sub_eq`, `Continuous.exists_continuousMap_integral_smul_sub_lt`,
  `Continuous.exists_mem_span_fourier_integral_smul_sub_lt`: periodic lift integrability,
  convolution commutation with CLMs, and uniform approximation on `AddCircle T`.

## Tags

Fourier, additive circle, character, Pontryagin dual
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℝ}

namespace TauCeti

end TauCeti

namespace Finset

open TauCeti

end Finset

namespace TauCeti

end TauCeti

open TauCeti

variable [Fact (0 < T)]

namespace ContinuousMap

end ContinuousMap

namespace TauCeti

/-- Convolving a continuous map `f : AddCircle T → E` against a continuous `R : AddCircle T → 𝕜`
gives an integrable integrand with respect to `haarAddCircle`. -/
theorem _root_.Continuous.integrable_smul_sub_haarAddCircle {𝕜 E : Type*} [TopologicalSpace 𝕜]
    [NormedAddCommGroup E] [SMul 𝕜 E] [ContinuousSMul 𝕜 E] {R : AddCircle T → 𝕜}
    (hR : Continuous R) {f : AddCircle T → E} (hf : Continuous f) (x : AddCircle T) :
    Integrable (fun u : AddCircle T ↦ R u • f (x - u)) haarAddCircle :=
  (hR.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

omit [Fact (0 < T)] in
/-- For continuous `T`-periodic `p`, `y ↦ fourier m y • hp.lift y` is interval integrable. -/
theorem _root_.Function.Periodic.intervalIntegrable_fourier_smul_lift {E : Type*}
    [NormedAddCommGroup E] [SMul ℂ E] [ContinuousSMul ℂ E] {p : ℝ → E}
    (hp : Function.Periodic p T) (hp_cont : Continuous p) (m : ℤ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ @AddCircle.fourier T m y • hp.lift y) μ a b :=
  have hl : Continuous hp.lift := continuous_coinduced_dom.2 hp_cont
  (((@AddCircle.fourier T m).continuous.comp continuous_quotient_mk').smul
    (hl.comp continuous_quotient_mk')).intervalIntegrable a b

/-- Convolving `x ↦ L (f x)` against a continuous kernel `R` commutes with `L`. -/
theorem _root_.ContinuousLinearMap.integral_smul_sub_haarAddCircle_comp {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[𝕜] F) {R : AddCircle T → 𝕜} (hR : Continuous R) {f : AddCircle T → E}
    (hf : Continuous f) (x : AddCircle T) :
    ∫ u : AddCircle T, R u • L (f (x - u)) ∂haarAddCircle =
      L (∫ u : AddCircle T, R u • f (x - u) ∂haarAddCircle) := by
  simpa only [map_smul] using L.integral_comp_comm (hR.integrable_smul_sub_haarAddCircle hf x)

/-- Convolving `f : AddCircle T → E` against `fourier m` yields `fourier m x • fourierCoeff f m`. -/
theorem integral_fourier_smul_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (f : AddCircle T → E) (x : AddCircle T) :
    ∫ u : AddCircle T, AddCircle.fourier m u • f (x - u) ∂haarAddCircle =
      AddCircle.fourier m x • AddCircle.fourierCoeff f m := by
  rw [← integral_sub_left_eq_self (fun u ↦ AddCircle.fourier m u • f (x - u)) haarAddCircle x,
      AddCircle.fourierCoeff]
  simp_rw [sub_sub_cancel, fourier_apply_sub, mul_smul, integral_smul]

/-- **Uniform convolution approximation by continuous kernels.** Every continuous Banach-valued map
`f : AddCircle T → E` is uniformly approximated by convolving against `K : C(AddCircle T, ℂ)`. -/
theorem _root_.Continuous.exists_continuousMap_integral_smul_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : AddCircle T → E}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ K : C(AddCircle T, ℂ),
      ∀ x : AddCircle T, ‖(∫ u : AddCircle T, K u • f (x - u) ∂haarAddCircle) - f x‖ < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  let tent : AddCircle T → ℝ := fun u ↦ max 0 (1 - ‖u‖ / η)
  have htent : Continuous tent := by fun_prop
  let c : ℝ := ∫ u, tent u ∂haarAddCircle
  have hc : 0 < c := integral_pos_of_integrable_nonneg_ne_zero htent
    (htent.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ ↦ le_max_left _ _)
    (by simp [tent] : tent 0 ≠ 0)
  let k : AddCircle T → ℝ := fun u ↦ c⁻¹ * tent u
  have hsupp : Function.support k ⊆ Metric.ball 0 η := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]; by_contra h
    exact hu (by simp [k, tent, max_eq_left (sub_nonpos.2 ((one_le_div hη).2 (not_lt.1 h)))])
  refine ⟨⟨fun u ↦ (k u : ℂ), by fun_prop⟩, fun x ↦ ?_⟩
  have hconv := MeasureTheory.dist_convolution_le (μ := haarAddCircle) (x₀ := x) (z₀ := f x)
    (half_pos hε).le hsupp (fun _ ↦ mul_nonneg (inv_nonneg.2 hc.le) (le_max_left _ _))
    (by rw [integral_const_mul, inv_mul_cancel₀ hc.ne']) hf.aestronglyMeasurable
    fun y hy ↦ (huc (Metric.mem_ball.1 hy)).le
  rw [MeasureTheory.convolution_def, dist_eq_norm] at hconv
  simpa [Complex.coe_smul] using hconv.trans_lt (half_lt_self hε)

/-- **Uniform convolution approximation by scalar trigonometric polynomials.** Every continuous
Banach-valued map `f : AddCircle T → E` is uniformly approximated by convolving against
`Q ∈ Submodule.span ℂ (Set.range fourier)`. -/
theorem _root_.Continuous.exists_mem_span_fourier_integral_smul_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : AddCircle T → E}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := T))),
      ∀ x : AddCircle T, ‖(∫ u : AddCircle T, Q u • f (x - u) ∂haarAddCircle) - f x‖ < ε := by
  obtain ⟨K, hconvK⟩ := hf.exists_continuousMap_integral_smul_sub_lt (half_pos hε)
  obtain ⟨M, hM, hfb⟩ := (isCompact_univ.image hf).isBounded.exists_pos_norm_le
  have hdense : K ∈ (Submodule.span ℂ
      (Set.range (AddCircle.fourier (T := T)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨Q, hQmem, hQK⟩ :=
    Metric.mem_closure_iff.1 hdense (ε / (2 * M)) (div_pos hε (by positivity))
  rw [dist_comm, dist_eq_norm] at hQK
  refine ⟨Q, hQmem, fun x ↦ (norm_sub_le_norm_sub_add_norm_sub _
    (∫ u, K u • f (x - u) ∂haarAddCircle) _).trans_lt ?_⟩
  rw [← integral_sub (Q.continuous.integrable_smul_sub_haarAddCircle hf x)
    (K.continuous.integrable_smul_sub_haarAddCircle hf x)]
  have hdiff : ‖∫ u, (Q u • f (x - u) - K u • f (x - u)) ∂haarAddCircle‖ < ε / 2 :=
    (norm_integral_le_of_norm_le_const (.of_forall fun u ↦ by
      rw [← sub_smul, norm_smul]
      exact mul_le_mul ((Q - K).norm_coe_le_norm u)
        (hfb _ (Set.mem_image_of_mem _ (Set.mem_univ _))) (norm_nonneg _) (norm_nonneg _))).trans_lt
      (by rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
          exact (mul_lt_mul_of_pos_right hQK hM).trans_eq (by field_simp))
  linarith [hconvK x]

noncomputable section VectorLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompleteSpace E]

end VectorLp

end TauCeti

namespace AddChar

end AddChar

namespace ContinuousMonoidHom

end ContinuousMonoidHom

namespace TauCeti

end TauCeti
