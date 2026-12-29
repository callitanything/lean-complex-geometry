/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Frequency/Multiplier.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# Frequency multipliers in the Kohn–Nirenberg calculus

A coefficient `b(ξ)` that depends only on the frequency quantizes to a Fourier multiplier
`b(D)`: with the left quantization `Op(a) u (x) = ∫ exp(2πi ⟪x, ζ⟫) a(x, 2πζ) (𝓕 u ζ) dζ` of
`TauCeti.quantizeSchwartzValue`, the Fourier transform of `Op(b) u` is `ζ ↦ b(2πζ) (𝓕 u ζ)`.
For operator-valued `b` of temperate growth this is a continuous linear map of Schwartz spaces,
`TauCeti.quantizeFrequencyCLM b : 𝓢(E, V) →L[ℂ] 𝓢(E, W)`, extending Mathlib's scalar
`SchwartzMap.fourierMultiplierCLM` to matrix-valued (bundle) symbols.

Composition on the right with a frequency multiplier is exact in the left quantization:
`Op(a) ∘ Op(b) = Op(a b)`, with the pointwise product `a(x, ξ) ∘ b(ξ)`, and no lower-order
correction (`TauCeti.quantizeSchwartzValue_quantizeFrequencyCLM`). In particular composing a
quantization with Mathlib's Bessel potential `J^s`, the Fourier multiplier
`(1 + ‖ζ‖²) ^ (s / 2)` in Mathlib's frequency `ζ`, multiplies its symbol by the Bessel weight
`(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency `ξ = 2πζ`. Composition on the left is not
exact: for a symbol `a` with compact spatial support, `b(D) ∘ Op(a)` is the quantization of the
composition symbol `b # a` (`TauCeti.Symbol.sharp`). That symbol need not have compact spatial
support, but its estimates hold uniformly in the position (`TauCeti.Symbol.IsUniform.sharp`). So
composing such a quantization on either side with the Bessel potential `J^s` stays in the calculus
of uniform symbols. For the Bessel multiplier `J² = 1 - (2π)⁻² Δ` of order `2` and an arbitrary
uniform symbol `a`, the left composition is given by the commutator with the Laplacian
(`TauCeti.Symbol.besselMultiplier_two_quantizeUniformCLM`), so that `J² ∘ Op(a)` is again the
quantization of a uniform symbol.

On `ℝⁿ`, a smooth coefficient `b(ξ)` with `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` is a symbol of order
`m` with estimates uniform in the position (`TauCeti.Symbol.ofFrequency`), and its quantization
is `b(D)`. For the examples of `TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic`, the
quantization of the Bessel weight (`TauCeti.Symbol.besselPotential`, of order `s`) is Mathlib's
Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)`, the Schwartz-space form of
`TemperedDistribution.besselPotential`, and the quantization of the linear coefficient `⟪ξ, v⟫`
(`TauCeti.Symbol.ofInner`) is `-i ∂_v`.

## Main declarations

* `TauCeti.quantizeFrequencyCLM`: the Fourier multiplier `b(D)` of an operator-valued
  frequency coefficient, with `TauCeti.fourier_quantizeFrequencyCLM_apply` and
  `TauCeti.quantizeSchwartzValue_comp_snd`.
* `TauCeti.quantizeSchwartzValue_quantizeFrequencyCLM`: `Op(a) (b(D) u) = Op(a b) u`, and
  `TauCeti.quantizeSchwartzValue_fourierMultiplierCLM` for Mathlib's scalar multipliers, which
  are frequency multipliers by `TauCeti.fourierMultiplierCLM_eq_quantizeFrequencyCLM`.
* `TauCeti.quantizeFrequencyCLM_comp`: frequency multipliers compose by the pointwise product.
* `TauCeti.quantizeFrequencyCLM_compSubConstCLM`: frequency multipliers commute with translations.
* `TauCeti.quantizeFrequencyCLM_eq_zero_iff`: `b(D) = 0` exactly when `b = 0`.
* `TauCeti.quantizeFrequencyCLM_besselWeight`,
  `TauCeti.toTemperedDistribution_quantizeFrequencyCLM_besselPotential`: the Bessel weight
  quantizes to Mathlib's Bessel multiplier and Bessel potential.
* `TauCeti.Symbol.quantizeSchwartzValue_ofFrequency`,
  `TauCeti.Symbol.quantizeUniformCLM_ofFrequency`: the frequency-only symbol
  `TauCeti.Symbol.ofFrequency` quantizes to `b(D)`.
* `TauCeti.Symbol.quantizeSchwartzValue_ofFrequency_sharp`,
  `TauCeti.Symbol.quantizeSchwartzValue_besselPotential_sharp`: `c(D) ∘ Op(a) = Op(c # a)` and
  `J^s ∘ Op(a) = Op(⟨ξ / 2π⟩ ^ s # a)` for a symbol `a` with compact spatial support.
* `TauCeti.Symbol.quantizeUniformCLM_ofSchwartzFrequency`: a Schwartz frequency coefficient
  `f(ξ)` quantizes to `f(D)`.
* `TauCeti.Symbol.quantizeSchwartzValue_besselPotential` and
  `TauCeti.Symbol.quantizeSchwartzValue_ofInner`: the quantizations of the example symbols.
* `TauCeti.Symbol.quantizeUniformCLM_comp_quantizeFrequencyCLM`,
  `TauCeti.Symbol.quantizeFrequencyCLM_comp_quantizeUniformCLM`: for a smooth frequency
  coefficient `b(ξ)` with the symbol estimates `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m' - k)` of some order
  `m'`, the operator forms `Op(a) ∘ b(D) = Op(a b)` for a uniform symbol `a` and
  `b(D) ∘ Op(a) = Op(b # a)` for `a` with compact spatial support, as continuous linear maps of
  Schwartz spaces.
* `TauCeti.Symbol.quantizeUniformCLM_comp_besselMultiplier`,
  `TauCeti.Symbol.besselMultiplier_comp_quantizeUniformCLM`: their Bessel cases
  `Op(a) ∘ J^t = Op(a ⟨ξ / 2π⟩ ^ t)` for uniform `a` and `J^t ∘ Op(a) = Op(⟨ξ / 2π⟩ ^ t # a)` for
  `a` with compact spatial support.
* `TauCeti.Symbol.quantizeUniformCLM_comp_besselPotential_two`: `Op(a) ∘ J²` is `J² ∘ Op(a)` plus
  `(2π)⁻²` times the quantization of the Laplacian commutator symbol.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.1)–(1.4) and (2.5)–(2.7).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff LineDeriv
open MeasureTheory Real FourierTransform

noncomputable section

namespace TauCeti

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

open scoped Classical in
/-- The quantization `b(D)` of a coefficient `b(ξ)` depending only on the angular frequency, as a
continuous linear map of Schwartz spaces: `u ↦ 𝓕⁻ (ζ ↦ b(2πζ) (𝓕 u ζ))`. For a scalar
coefficient this is Mathlib's `SchwartzMap.fourierMultiplierCLM` with the frequency rescaled by
`2π` (`TauCeti.quantizeFrequencyCLM_smul_id`). If `b` does not have temperate growth, the map is
defined to be `0`. -/
def quantizeFrequencyCLM (b : E → V →L[ℂ] W) : 𝓢(E, V) →L[ℂ] 𝓢(E, W) :=
  if hb : b.HasTemperateGrowth then
    fourierInvCLM ℂ 𝓢(E, W) ∘L
      SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ W)
        (g := fun ζ : E ↦ b ((2 * π) • ζ)) (by fun_prop) ∘L
      fourierCLM ℂ 𝓢(E, V)
  else 0

variable [CompleteSpace W] {b : E → V →L[ℂ] W}

/-- The Fourier transform of `b(D) u` is `ζ ↦ b(2πζ) (𝓕 u ζ)`. -/
@[simp]
theorem fourier_quantizeFrequencyCLM_apply (hb : b.HasTemperateGrowth) (u : 𝓢(E, V)) (ζ : E) :
    𝓕 (quantizeFrequencyCLM b u) ζ = b ((2 * π) • ζ) (𝓕 u ζ) := by
  simp [quantizeFrequencyCLM, hb]

/-- **Quantization of a frequency-only coefficient.** The left quantization of `(x, ξ) ↦ b(ξ)` is
the Fourier multiplier `b(D)`. -/
theorem quantizeSchwartzValue_comp_snd (hb : b.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue (fun p ↦ b p.2) u x = quantizeFrequencyCLM b u x := by
  conv_rhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, W)) (quantizeFrequencyCLM b u)]
  rw [quantizeSchwartzValue_eq_fourierInv, SchwartzMap.fourierInv_coe]
  exact congrArg (fun f : E → W ↦ 𝓕⁻ f x)
    (funext fun ζ ↦ (fourier_quantizeFrequencyCLM_apply hb u ζ).symm)

/-- **Composition with a frequency multiplier on the right is exact.** In the left quantization,
`Op(a) ∘ b(D) = Op(a b)` for the pointwise product `(a b)(x, ξ) = a(x, ξ) ∘ b(ξ)`. -/
theorem quantizeSchwartzValue_quantizeFrequencyCLM (hb : b.HasTemperateGrowth)
    (a : E × E → W →L[ℂ] U) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue a (quantizeFrequencyCLM b u) x =
      quantizeSchwartzValue (fun p ↦ (a p).comp (b p.2)) u x := by
  simp [quantizeSchwartzValue_def, hb]

/-- For a scalar coefficient `g(ξ)`, the multiplier `g(D)` is Mathlib's Fourier multiplier with
the frequency rescaled by `2π`. -/
theorem quantizeFrequencyCLM_smul_id [CompleteSpace V] {g : E → ℂ} (hg : g.HasTemperateGrowth) :
    quantizeFrequencyCLM (fun ξ ↦ g ξ • ContinuousLinearMap.id ℂ V) =
      SchwartzMap.fourierMultiplierCLM V (fun ζ ↦ g ((2 * π) • ζ)) := by
  ext u x
  rw [← quantizeSchwartzValue_comp_snd (by fun_prop),
    quantizeSchwartzValue_eq_fourierMultiplierCLM hg]

omit [CompleteSpace W] in
/-- Mathlib's scalar Fourier multiplier `g(D)` in the frequency `ζ` is the multiplier with
coefficient `g(ξ / 2π)` in the angular frequency `ξ = 2πζ`. -/
theorem fourierMultiplierCLM_eq_quantizeFrequencyCLM [CompleteSpace V] {g : E → ℂ}
    (hg : g.HasTemperateGrowth) :
    SchwartzMap.fourierMultiplierCLM V g =
      quantizeFrequencyCLM (fun ξ ↦ g ((2 * π)⁻¹ • ξ) • ContinuousLinearMap.id ℂ V) := by
  rw [quantizeFrequencyCLM_smul_id (by fun_prop)]
  simp only [inv_smul_smul₀ (by positivity : (2 * π) ≠ 0)]

omit [CompleteSpace W] in
/-- **Composition with a scalar Fourier multiplier on the right.** For Mathlib's multiplier
`g(D)` in the frequency `ζ`, `Op(a) ∘ g(D) = Op(g(ξ / 2π) a)` in the angular frequency `ξ`. -/
theorem quantizeSchwartzValue_fourierMultiplierCLM [CompleteSpace V] {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue a (SchwartzMap.fourierMultiplierCLM V g u) x =
      quantizeSchwartzValue (fun p ↦ g ((2 * π)⁻¹ • p.2) • a p) u x := by
  rw [fourierMultiplierCLM_eq_quantizeFrequencyCLM hg,
    quantizeSchwartzValue_quantizeFrequencyCLM (by fun_prop)]
  simp

/-- **The Bessel weight quantizes to the Bessel multiplier.** The multiplier with coefficient
`(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency `ξ` is Mathlib's Fourier multiplier
`(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`. -/
theorem quantizeFrequencyCLM_besselWeight [CompleteSpace V] (s : ℝ) :
    quantizeFrequencyCLM (fun ξ : E ↦
        (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) =
      SchwartzMap.fourierMultiplierCLM V (fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
  (fourierMultiplierCLM_eq_quantizeFrequencyCLM
    (g := fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop)).symm

end Multiplier

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

section Frequency

variable {b : CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
  (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))

end Frequency

section Examples

/-- The quantization of the Bessel weight is the Schwartz-space form of Mathlib's Bessel potential:
the Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`. -/
theorem quantizeSchwartzValue_besselPotential (s : ℝ) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (besselPotential s : Symbol n V V s).coefficient u x =
      SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u x := by
  rw [funext (coefficient_besselPotential (n := n) (V := V) s),
    quantizeSchwartzValue_eq_fourierMultiplierCLM
      (g := fun ξ ↦ (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop)]
  simp only [inv_smul_smul₀ (by positivity : (2 * π) ≠ 0)]

end Examples

section Uniform

variable [CompleteSpace V] [CompleteSpace W]

omit [CompleteSpace W] in
/-- **Composition with a frequency multiplier on the right is exact.** For a uniform symbol `a` and
a smooth frequency coefficient `b(ξ)` with the symbol estimates `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m' - k)`
of some order `m'`, `Op(a) ∘ b(D) = Op(a b)` with the pointwise product of `a` and the
frequency-only symbol `b`. -/
theorem quantizeUniformCLM_comp_quantizeFrequencyCLM {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {m' : ℝ} {b : CoordinateSpace n → U →L[ℂ] V} (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2))
    (a : Symbol n V W m) (ha : a.IsUniform) :
    quantizeUniformCLM a ha ∘L quantizeFrequencyCLM b =
      quantizeUniformCLM (a.comp (ofFrequency b hb hbound))
        (ha.comp (isUniform_ofFrequency hb hbound)) := by
  ext u x
  rw [ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply, quantizeUniformCLM_apply,
    quantizeSchwartzValue_quantizeFrequencyCLM
      (Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hb hbound)]
  congr 1
  ext1 p
  rw [coefficient_comp, coefficient_ofFrequency]

omit [CompleteSpace W] in
/-- **Composition with a Bessel multiplier on the right is exact.** `Op(a) ∘ J^t` is the
quantization of `a ⟨ξ / 2π⟩ ^ t`. -/
theorem quantizeUniformCLM_comp_besselMultiplier (a : Symbol n V W m) (ha : a.IsUniform)
    (t : ℝ) :
    quantizeUniformCLM a ha ∘L SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) =
      quantizeUniformCLM (a.comp (besselPotential t)) (ha.comp (isUniform_besselPotential t)) := by
  simp only [besselPotential_eq_ofFrequency]
  rw [← quantizeFrequencyCLM_besselWeight (E := CoordinateSpace n) (V := V) t]
  exact quantizeUniformCLM_comp_quantizeFrequencyCLM (contDiff_besselWeight_smul_id t)
    (exists_norm_iteratedFDeriv_besselWeight_smul_id_le t) a ha

end Uniform

end Symbol

end TauCeti
