/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/SimpleFunc/Lp.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Simple functions in `Lᵖ`: fibre decompositions and approximation

A simple function `f` is the sum of its fibre pieces, the constants `c` restricted to the fibres
`f ⁻¹' {c}` (`MeasureTheory.SimpleFunc.eq_sum_restrict_const`). If each piece is represented by an
element `u c` of `Lᵖ`, then a combination `∑ c, a c • u c` with coefficients depending on the
value is the class of `x ↦ a (f x) • f x` (`MeasureTheory.Lp.coeFn_sum_smul_restrict_const`). This
is how an analytic family built from the fibres of a simple function, as in the complex
interpolation of the Lebesgue couple, is evaluated pointwise.

For `p < ∞`, every function in `Lᵖ` is the limit in `Lᵖ` of a sequence of simple functions
lying in every `Lʳ` (`MeasureTheory.MemLp.exists_seq_simpleFunc_memLp_tendsto_eLpNorm_sub`): a
simple function in `Lᵖ` has level sets of finite measure. So data in `Lᵖ` can be approximated by
data in `L² ∩ Lᵖ`, to which Hilbert space methods apply, on a measure space of infinite measure.
For the same reason an integrable simple function lies in every `Lᵖ`
(`MeasureTheory.SimpleFunc.memLp_of_integrable`). A function in `Lᵖ`, `p < ∞`, that is strongly
measurable for a sub-σ-algebra is approximated in `Lᵖ` by simple functions of that sub-σ-algebra
(`MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt_of_stronglyMeasurable`). A multiplier
`v` that is strongly measurable for a sub-σ-algebra and bounded by `c ≥ 0` almost everywhere is
approximated by simple functions of that sub-σ-algebra, bounded by `c` everywhere, in the sense
that the products with a fixed function in `Lᵖ`, `p < ∞`, converge in `Lᵖ`
(`MeasureTheory.StronglyMeasurable.exists_simpleFunc_norm_le_eLpNorm_smul_sub_lt`).
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A combination of `Lᵖ` representatives `u c` of the fibre pieces of `f`, with coefficients
`a c` depending on the value, is the class of the weighted function `x ↦ a (f x) • f x`. -/
theorem coeFn_sum_smul_restrict_const (f : SimpleFunc α E) (a : E → 𝕜) (u : E → Lp E p μ)
    (hu : ∀ c, ⇑(u c) =ᵐ[μ] (SimpleFunc.const α c).restrict (f ⁻¹' {c})) :
    ⇑(∑ c ∈ f.range, a c • u c) =ᵐ[μ] fun x => a (f x) • f x := by
  have h : ∀ᵐ x ∂μ, ∀ c ∈ f.range,
      (a c • u c) x = a c • (SimpleFunc.const α c).restrict (f ⁻¹' {c}) x :=
    (eventually_all_finset f.range).2 fun c _ => by
      filter_upwards [coeFn_smul (a c) (u c), hu c] with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
  filter_upwards [coeFn_finsetSum f.range (fun c => a c • u c), h] with x hx hx'
  rw [hx, Finset.sum_apply, ← SimpleFunc.sum_smul_restrict_const_apply f a x]
  exact Finset.sum_congr rfl hx'

end MeasureTheory.Lp

namespace MeasureTheory.SimpleFunc

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

end MeasureTheory.SimpleFunc

namespace MeasureTheory.MemLp

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E]

end MeasureTheory.MemLp

namespace MeasureTheory.StronglyMeasurable

variable {α 𝕜 E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

end MeasureTheory.StronglyMeasurable
