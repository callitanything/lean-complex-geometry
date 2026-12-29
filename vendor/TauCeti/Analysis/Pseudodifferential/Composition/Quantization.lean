/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Composition/Quantization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Sobolev
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Composition of quantizations

For a symbol `a` of order `m'` and a symbol `b` of order `m` with compact spatial support, this file
shows that the quantization `Op(a # b)` of the composition symbol `a # b` (`TauCeti.Symbol.sharp`,
constructed in `TauCeti.Analysis.Pseudodifferential.Composition.Basic`) equals the composition
`Op(a) ∘ Op(b)` of the quantizations, and derives the main operator-level and symbol-level
consequences of this identity.

## Main results

* `TauCeti.Symbol.quantizeSchwartzValue_sharp`: **composition of quantizations**. For a Schwartz
  function `u`, `Op(a # b) u (x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 (Op(b) u) ζ) dζ`, the Fourier
  integral defining `Op(a)` applied to the function `Op(b) u`.
* `TauCeti.Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue`: `Op(a # b) u = Op(a) w`
  for the test function `w = Op(b) u`, and
  `TauCeti.Symbol.coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq`: `a # b` is the only
  symbol, of any order, whose quantization is `Op(a) ∘ Op(b)`.
* `TauCeti.Symbol.smul_quantizeSchwartzValue_sharp_eq_add`: a symbol identity
  `ψ(x) (c # b) = ψ(x) (1 + R)` gives the operator identity
  `ψ · Op(c) (Op(b) u) = ψ · u + Op(ψ R) u`, the form of a local right parametrix.
* `TauCeti.Symbol.quantizeUniformCLM_sharp`: for `a` uniform in the position,
  `Op(a # b) = Op(a) ∘ Op(b)` as continuous operators on Schwartz space.
* `TauCeti.Symbol.coordSub_smul_coefficient_sharp`: **commutator with a coordinate function**,
  `(x - z)ⱼ (a # b) = a # ((y - z)ⱼ b) + i (∂_{ξⱼ} a) # b`, where `(y - z)ⱼ b` is the composition
  with the symbol `TauCeti.Symbol.coordSubSymbol z j` of multiplication by `(y - z)ⱼ`.
* `TauCeti.Symbol.sharp_assoc`: **associativity**, `(a # b) # c = a # (b # c)` for `b` and `c` with
  compact spatial support, since both are the symbol of `Op(a) ∘ Op(b) ∘ Op(c)`.
* `TauCeti.Symbol.quantizeSobolev_sharp`: if `a` also has compact spatial support, then
  `Op(a # b) = Op(a) ∘ Op(b)` as operators between Bessel-potential spaces.

## Proof outline

The composition of quantizations follows from the formula
`𝓕 (Op(b) u) ζ' = ∫ b̂(ζ' - ζ, 2πζ) (𝓕 u ζ) dζ`
(`HasCompactSpatialSupport.fourier_quantizeSchwartzValue`), Fubini's theorem for an integrand
dominated by a convolution of integrable functions, and the change of frequency `ζ' = ζ + η`.
Uniqueness of the composition symbol then gives the commutator with a coordinate function and
associativity `(a # b) # c = a # (b # c)`, while density of Schwartz functions in Bessel-potential
spaces transfers the identity to `quantizeSobolev`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The composition of the quantizations -/

section Operator

variable {a : Symbol n W U m'} {b : Symbol n V W m}

/-- The double integrand of `Op(a) (Op(b) u)`, after inserting the Fourier transform of `Op(b) u`
from `HasCompactSpatialSupport.fourier_quantizeSchwartzValue`, is integrable in both frequencies:
up to a phase it is `sharpIntegrand a b (2 * π) (x, 2πζ) (ζ' - ζ)` applied to `𝓕 u ζ`, so it is
dominated by a convolution-type product `h(ζ) k(ζ' - ζ)` of integrable functions. -/
private theorem integrable_composeIntegrand (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2)))
      (volume.prod volume) := by
  obtain ⟨C, -, hC⟩ := hb.exists_norm_sharpIntegrand_le
    (a.exists_bound_coefficient {x} isCompact_singleton) ((n : ℝ) + 1) (R := 2 * π)
    (by linarith [Real.two_le_pi])
  have hh : Integrable fun ζ : CoordinateSpace n ↦
      (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) * ‖𝓕 u ζ‖ :=
    (𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) (m' + m)
  have hB : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) := by
    have h := hb.continuous_fourier_slice.comp (by fun_prop :
      Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1 - q.2, (2 * π) • q.2))
    simpa only [Function.comp_def] using h
  have hcont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2)) :=
    (Real.continuous_fourierChar.comp (by fun_prop)).smul
      (((a.contDiff_coefficient.continuous.comp (by fun_prop)).clm_apply
        (hB.clm_apply ((𝓕 u).continuous.comp continuous_snd))))
  refine ((hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    integrable_one_add_norm_sq_rpow_neg_succ_div_two).const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hξ : (2 * π) • q.2 + (2 * π) • (q.1 - q.2) = (2 * π) • q.1 := by
    rw [← smul_add, add_sub_cancel]
  have h := hC (2 * π) (abs_of_pos Real.two_pi_pos).le x rfl ((2 * π) • q.2) (q.1 - q.2)
  rw [sharpIntegrand_apply, norm_smul, Circle.norm_coe, one_mul, hξ] at h
  rw [Circle.norm_smul, ContinuousLinearMap.mul_apply']
  calc ‖a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2))‖
      ≤ ‖(a.coefficient (x, (2 * π) • q.1)).comp
          (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2))‖ * ‖𝓕 u q.2‖ :=
        ((a.coefficient (x, (2 * π) • q.1)).comp
          (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2))).le_opNorm (𝓕 u q.2)
    _ ≤ C * (1 + ‖(2 * π) • q.2‖ ^ 2) ^ ((m' + m) / 2) *
          (1 + ‖q.1 - q.2‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * ‖𝓕 u q.2‖ := by gcongr
    _ = _ := by ring

/-- For fixed `ζ'`, the inner integrand `ζ ↦ b̂(ζ' - ζ, 2πζ) (𝓕 u ζ)` of `𝓕 (Op(b) u) ζ'` is
integrable. -/
private theorem integrable_fourier_slice_apply (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (ζ' : CoordinateSpace n) :
    Integrable fun ζ ↦ 𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) (𝓕 u ζ) := by
  obtain ⟨Cb, _, hCb⟩ := hb.exists_norm_fourier_slice_le 0
  have hB : Continuous fun ζ : CoordinateSpace n ↦
      𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) := by
    have h := hb.continuous_fourier_slice.comp (by fun_prop :
      Continuous fun ζ : CoordinateSpace n ↦ (ζ' - ζ, (2 * π) • ζ))
    simpa only [Function.comp_def] using h
  refine (((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) m).const_mul Cb).mono'
    (hB.clm_apply (𝓕 u).continuous).aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have h := hCb (ζ' - ζ) ((2 * π) • ζ)
  simp only [neg_zero, zero_div, Real.rpow_zero, mul_one] at h
  calc _ ≤ Cb * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖ := by gcongr
    _ = _ := by ring

/-- **Composition of quantizations.** For a symbol `b` with compact spatial support, the
quantization of the composition symbol `a # b` is
`Op(a # b) u (x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 (Op(b) u) ζ) dζ`: the defining Fourier
integral of `quantizeSchwartzValue a.coefficient`, evaluated on the function `Op(b) u` in place of
a Schwartz function. -/
theorem quantizeSchwartzValue_sharp [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.sharp b hb).coefficient u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ •
        a.coefficient (x, (2 * π) • ζ) (𝓕 (quantizeSchwartzValue b.coefficient u) ζ) := by
  set F : CoordinateSpace n → CoordinateSpace n → U := fun ζ' ζ ↦ 𝐞 ⟪ζ', x⟫ •
    a.coefficient (x, (2 * π) • ζ')
      (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) (𝓕 u ζ)) with hFdef
  have hF : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ F q.1 q.2)
      (volume.prod volume) := integrable_composeIntegrand hb u x
  have hR : (∫ ζ', 𝐞 ⟪ζ', x⟫ • a.coefficient (x, (2 * π) • ζ')
      (𝓕 (quantizeSchwartzValue b.coefficient u) ζ')) = ∫ ζ', ∫ ζ, F ζ' ζ := by
    refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
    beta_reduce
    rw [hb.fourier_quantizeSchwartzValue u ζ',
      ← (a.coefficient (x, (2 * π) • ζ')).integral_comp_comm
        (integrable_fourier_slice_apply hb u ζ')]
    simp only [hFdef, Circle.smul_def, integral_smul]
  rw [hR, integral_integral_swap hF, quantizeSchwartzValue_def]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  beta_reduce
  rw [← integral_add_right_eq_self (fun ζ' ↦ F ζ' ζ) ζ]
  have hint : Integrable (fun η ↦ (𝐞 ⟪η, x⟫ : ℂ) •
      (a.coefficient (x, (2 * π) • ζ + (2 * π) • η)).comp
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) η)) :=
    (hb.integrable_sharpIntegrand (a := a) (2 * π) (x, (2 * π) • ζ)).congr
      (.of_forall fun η ↦ sharpIntegrand_apply a b (2 * π) (x, (2 * π) • ζ) η)
  rw [coefficient_sharp, ContinuousLinearMap.integral_apply hint, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [hFdef, add_sub_cancel_right, smul_add, smul_apply,
    ContinuousLinearMap.comp_apply, Circle.smul_def, smul_smul, inner_add_left,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [add_comm ((2 * π) • η), mul_comm]

/-- **Composition of quantizations**, as operators: for a symbol `b` with compact spatial support,
`Op(b) u` is a test function `w` for every Schwartz function `u`, and `Op(a # b) u = Op(a) w`. -/
theorem quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.sharp b hb).coefficient u x =
      quantizeSchwartzValue a.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x := by
  have hw : ⇑((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (b.contDiff_quantizeSchwartzValue u)) = quantizeSchwartzValue b.coefficient u :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  rw [quantizeSchwartzValue_sharp hb, quantizeSchwartzValue_def, SchwartzMap.fourier_coe, hw]

end Operator

/-! ### Commutator with a coordinate function -/

section Commutator

end Commutator

/-! ### Associativity -/

section Assoc

variable {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] [CompleteSpace V]
  [CompleteSpace W] [CompleteSpace U] [CompleteSpace U'] {m'' : ℝ}

end Assoc

/-! ### The composition on Bessel-potential spaces -/

section Sobolev

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {a : Symbol n W U m'} {b : Symbol n V W m}

end Sobolev

end Symbol

end TauCeti
