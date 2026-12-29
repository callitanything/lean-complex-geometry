/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TemperedDistribution/TestFunction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Tempered distributions and test functions

Two complex-linear tempered distributions agree if they agree on real-valued smooth,
compactly supported functions, embedded in complex Schwartz space. This connects the real
test functions used to define weak derivatives with the complex tests used in Fourier analysis.
On the Fourier side, they agree if they agree on the band-limited Schwartz functions, those whose
Fourier transform has compact support, since these are the inverse Fourier transforms of the
compactly supported ones.

Since test functions are Schwartz functions (`TestFunction.toSchwartzMapCLM`), a tempered
distribution `u` restricts to a distribution on every open set `Ω`, whose value on a real test
function `φ` is `u φ` (`TemperedDistribution.toDistribution`). On `Ω = E` the restriction loses
nothing (`TemperedDistribution.toDistribution_injective`), so `𝓢'(E, F)` is a space of
distributions, and the local notions defined for distributions on open sets, such as supports,
singular supports and wave front sets, apply to tempered distributions through it.

The density input is Mathlib's `SchwartzMap.dense_hasCompactSupport`.

## Main declarations

* `TemperedDistribution.ext_real`: tempered distributions are determined by their values on real
  compactly supported Schwartz functions.
* `TemperedDistribution.eq_zero_of_forall_hasCompactSupport_fourier`: dually, a tempered
  distribution vanishing on every Schwartz function whose Fourier transform has compact support is
  zero.
* `TemperedDistribution.toDistribution`: the restriction of a tempered distribution to the test
  functions on an open set, as a complex-linear map `𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F)`.
* `TemperedDistribution.toDistribution_injective`: the restriction to all of `E` is injective.
* `TemperedDistribution.restrictCLM_toDistribution`: restricting further to an open subset with
  `Distribution.restrictCLM` gives the restriction to that subset.
* `TemperedDistribution.dsupport_toDistribution_subset`: restriction does not enlarge the support.
* `TemperedDistribution.toDistribution_lineDerivOp`,
  `TemperedDistribution.toDistribution_toTemperedDistribution`: restriction commutes with
  directional derivatives, and sends the tempered distribution of an `Lᵖ` function to its
  distribution.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1.
-/

public section

noncomputable section

namespace TemperedDistribution

open scoped SchwartzMap Distributions LineDeriv
open TopologicalSpace MeasureTheory

section Ext

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]

/-- Real-valued compactly supported Schwartz functions determine a complex-linear tempered
distribution with values in a Hausdorff complex module. The real functions are embedded in
complex Schwartz space by `Complex.ofRealCLM`.
-/
theorem ext_real {u v : 𝓢'(E, F)}
    (h : ∀ φ : 𝓢(E, ℝ), HasCompactSupport φ →
      u (φ.postcompCLM Complex.ofRealCLM) = v (φ.postcompCLM Complex.ofRealCLM)) : u = v := by
  have hreal : ∀ φ : 𝓢(E, ℝ),
      u (φ.postcompCLM Complex.ofRealCLM) = v (φ.postcompCLM Complex.ofRealCLM) := by
    exact (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)).induction h
      (isClosed_eq
        (u.continuous.comp (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous)
        (v.continuous.comp (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous))
  ext φ
  rw [← SchwartzMap.postcompCLM_re_add_I_smul_im φ]
  simp only [map_add, map_smul, hreal]

end Ext

section Fourier

open scoped FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

end Fourier

/-! ### Tempered distributions as distributions -/

section ToDistribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (Ω : Opens E) in
/-- **A tempered distribution is a distribution.** The restriction of a tempered distribution `u`
to the real test functions on an open set `Ω`, embedded in complex Schwartz space: its value on a
test function `φ` is `u φ` (`TemperedDistribution.toDistribution_apply`). -/
def toDistribution : 𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F) where
  -- `𝓢'(E, F)` is `𝓢(E, ℂ) →L[ℂ] F` with the topology of pointwise convergence, a type synonym
  -- with the same underlying continuous linear maps.
  toFun u := ((u : 𝓢(E, ℂ) →L[ℂ] F).restrictScalars ℝ).comp
    ((TestFunction.toSchwartzMapCLM ℝ).comp (TestFunction.postcompCLM Complex.ofRealCLM))
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

/-- The value of the restriction of a tempered distribution `u` on a real test function `φ` is the
value of `u` on `φ`, viewed as a complex Schwartz function. -/
@[simp]
theorem toDistribution_apply {Ω : Opens E} (u : 𝓢'(E, F)) (φ : 𝓓(Ω, ℝ)) :
    toDistribution Ω u φ =
      u (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) :=
  (rfl)

end ToDistribution

end TemperedDistribution
