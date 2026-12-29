/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Frequency/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Global
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
public import TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing

/-!
# Examples of frequency-only symbols

A smooth coefficient `b(ξ)` with `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` is a symbol of order `m`
(`TauCeti.Symbol.ofFrequency`). This file constructs frequency symbols on `ℝⁿ`:

* `TauCeti.Symbol.besselPotential`: the Bessel weight `(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular
  frequency `ξ`, a uniform symbol of order `s`, unfolded to `TauCeti.Symbol.ofFrequency` by
  `TauCeti.Symbol.besselPotential_eq_ofFrequency`. Composing with it is additive in `s`
  (`TauCeti.Symbol.besselPotential_comp_besselPotential`,
  `TauCeti.Symbol.coefficient_comp_besselPotential_comp_besselPotential`) and trivial for `s = 0`
  (`TauCeti.Symbol.coefficient_comp_besselPotential_zero`);
* `TauCeti.Symbol.ofSchwartzFrequency`: a Schwartz coefficient as a uniform symbol of every real
  order, hence a smoothing and a uniformly smoothing symbol
  (`TauCeti.Symbol.isUniformlySmoothing_ofSchwartzFrequency`);
* `TauCeti.Symbol.ofInner`: the linear coefficient `⟪ξ, v⟫`, a uniform symbol of order `1`. For
  `v ≠ 0` and a nontrivial fibre it has no smaller order
  (`TauCeti.Symbol.not_exists_coefficient_eq_ofInner_coefficient`).

Their quantizations, Mathlib's Bessel potential and the derivative `-i ∂_v`, are identified in
`TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.4).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open scoped RealInnerProductSpace ContDiff SchwartzMap
open Real

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {m : ℝ}

/-- The Bessel weight `(1 + ‖ξ / 2π‖²) ^ (s / 2)` satisfies the symbol estimates of order `s`. -/
private theorem exists_norm_iteratedFDeriv_besselWeight_le (s : ℝ) (k : ℕ) :
    ∃ C, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ξ : CoordinateSpace n ↦ (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
  rw [sub_div]
  exact exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le (by positivity) (s / 2) k

/-- The Bessel weight `(1 + ‖ξ / 2π‖²) ^ (s / 2)`, as a multiple of the identity, is smooth. -/
theorem contDiff_besselWeight_smul_id (s : ℝ) :
    ContDiff ℝ ∞ fun ξ : CoordinateSpace n ↦
      (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V :=
  (Complex.ofRealCLM.contDiff.comp
    (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow _ _).1).smul contDiff_const

/-- The Bessel weight `(1 + ‖ξ / 2π‖²) ^ (s / 2)`, as a multiple of the identity, satisfies the
symbol estimates of order `s`. -/
theorem exists_norm_iteratedFDeriv_besselWeight_smul_id_le (s : ℝ) (k : ℕ) :
    ∃ C, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ξ : CoordinateSpace n ↦
        (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
  simpa only [ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply] using
    ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le
      (Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ V))
      ((Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow _ _).1.of_le (mod_cast le_top))
      (exists_norm_iteratedFDeriv_besselWeight_le s k)

/-- The Bessel weight `⟨ξ / 2π⟩ ^ s = (1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency, a
uniform symbol of order `s` (`TauCeti.Symbol.isUniform_besselPotential`). Its quantization is
Mathlib's Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`
(`TauCeti.Symbol.quantizeSchwartzValue_besselPotential`), which as a tempered distribution is
Mathlib's Bessel potential `TemperedDistribution.besselPotential`
(`TauCeti.toTemperedDistribution_quantizeFrequencyCLM_besselPotential`). -/
def besselPotential (s : ℝ) : Symbol n V V s :=
  ofFrequency _ (contDiff_besselWeight_smul_id s)
    (exists_norm_iteratedFDeriv_besselWeight_smul_id_le s)

/-- `TauCeti.Symbol.besselPotential` is the frequency-only symbol of the Bessel weight. -/
theorem besselPotential_eq_ofFrequency (s : ℝ) :
    (besselPotential s : Symbol n V V s) =
      ofFrequency _ (contDiff_besselWeight_smul_id s)
        (exists_norm_iteratedFDeriv_besselWeight_smul_id_le s) := by
  rfl

@[simp]
theorem coefficient_besselPotential (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    (besselPotential s : Symbol n V V s).coefficient p =
      (((1 + ‖(2 * π)⁻¹ • p.2‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V :=
  coefficient_ofFrequency _ _ p

theorem isUniform_besselPotential (s : ℝ) : (besselPotential s : Symbol n V V s).IsUniform :=
  isUniform_ofFrequency _ _

/-- The coefficient `⟪ξ, v⟫` of `D_v = -i ∂_v` (`TauCeti.Symbol.quantizeSchwartzValue_ofInner`),
a uniform symbol of order `1` (`TauCeti.Symbol.isUniform_ofInner`). For `v ≠ 0` and a nontrivial
fibre `V` it is not a symbol of any order `m < 1`
(`TauCeti.Symbol.not_exists_coefficient_eq_ofInner_coefficient`). -/
def ofInner (v : CoordinateSpace n) : Symbol n V V 1 :=
  ofFrequency (fun ξ ↦ ((⟪ξ, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).smul contDiff_const)
    fun k ↦ by
      simpa only [ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply] using
        ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le
          (Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ V)) (g := fun ξ ↦ ⟪ξ, v⟫)
          ((contDiff_id.inner ℝ contDiff_const).of_le (mod_cast le_top))
          (by
            rw [show (fun ξ : CoordinateSpace n ↦ ⟪ξ, v⟫) = innerSL ℝ v from
              funext fun ξ ↦ by rw [innerSL_apply_apply, real_inner_comm]]
            exact (isGlobalSymbol_iff.1 (innerSL ℝ v).isGlobalSymbol).2 k)

@[simp]
theorem coefficient_ofInner (v : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    (ofInner v : Symbol n V V 1).coefficient p =
      ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V :=
  coefficient_ofFrequency _ _ p

theorem isUniform_ofInner (v : CoordinateSpace n) : (ofInner v : Symbol n V V 1).IsUniform :=
  isUniform_ofFrequency _ _

section SchwartzFrequency

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

end SchwartzFrequency

end Symbol

end TauCeti
