/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/TestFunctionLp/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Translation
public import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Holder
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Test functions as elements of `Lp`

This file provides the generic bridge from compactly supported test functions on an open set to
`Lp` classes. A test function belongs to every `Lᵖ` space for any measure finite on compact sets.
The construction is used by the closed-graph presentations of weak Sobolev spaces.

The bridge is linear: `TauCeti.testFunctionLp_add`, `TauCeti.testFunctionLp_sub` and
`TauCeti.testFunctionLp_smul` record that passing to the `Lᵖ` class commutes with the vector
space structure of the test functions, and `TauCeti.testFunctionLpₗ` bundles it as a linear map.
For an inner product space,
`TauCeti.gradientTestFunctionLp` and `TauCeti.gradientTestFunctionLpₗ` provide the parallel
construction for the gradient. These facts make the image of `C_c^∞(Ω)` in an `Lᵖ`-based function
space a subspace. On the whole space, passing a test function or its gradient to `Lᵖ`
commutes with translation, as recorded by `TauCeti.testFunctionLp_translateTestFunction` and
`TauCeti.gradientTestFunctionLp_translateTestFunction`, and turns dilation of test functions into
the normalized `Lᵖ` dilation `MeasureTheory.Measure.dilateLp`, up to an explicit power of the
factor, as recorded by `TauCeti.testFunctionLp_dilateTestFunction` and
`TauCeti.gradientTestFunctionLp_dilateTestFunction`.

A distributional derivative bounded by the `Lᵠ` norm of test functions extends by Hahn–Banach
to a bounded functional on `Lᵠ(Ω)` for every `q ≥ 1`. At `q = 2`, the negative of its Riesz
representative is a weak derivative:
`TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le`.
`ContDiffOn.enorm_integral_lineDeriv_smul_le` supplies the corresponding conjugate-exponent
test bound for a smooth map, using its actual `Lᵖ` derivative seminorm.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {Omega : Opens E}

/-- A test function on `Omega` lies in every `Lᵠ(Omega)`: it is continuous with compact support. -/
theorem memLp_testFunction (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    MemLp (phi : E → ℝ) q (mu.restrict Omega) :=
  phi.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport

/-- A test function on `Omega` as an element of `Lᵠ(Omega)`. -/
def testFunctionLp (q : ENNReal) (phi : 𝓓(Omega, ℝ)) : Lp ℝ q (mu.restrict Omega) :=
  (memLp_testFunction (mu := mu) q phi).toLp phi

@[simp]
theorem testFunctionLp_apply_ae (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂mu.restrict Omega, testFunctionLp (mu := mu) q phi x = phi x :=
  (memLp_testFunction (mu := mu) q phi).coeFn_toLp

section Injectivity

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [OpensMeasurableSpace F] {nu : Measure F} [IsFiniteMeasureOnCompacts nu] [nu.IsOpenPosMeasure]
  {U : Opens F}

end Injectivity

section Representation

variable [IsLocallyFiniteMeasure (mu.restrict Omega)]

end Representation

section TestBound

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [BorelSpace E] [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

end TestBound

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Omega : Opens E}

/-! ### The gradient of a test function -/

variable [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
  [IsFiniteMeasureOnCompacts mu]

end Gradient

/-! ### Translation on the whole space -/

section Translation

variable [MeasurableAdd E] [mu.IsAddRightInvariant] {q : ENNReal} [Fact (1 ≤ q)]

end Translation

section GradientTranslation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [BorelSpace E] {mu : Measure E} [IsFiniteMeasureOnCompacts mu]
  [mu.IsAddRightInvariant] {q : ENNReal} [Fact (1 ≤ q)]

end GradientTranslation

/-! ### Dilation on the whole space -/

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {q : ENNReal}
  [Fact (1 ≤ q)] {r : ℝ}

open Module

end Dilation

section GradientDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {q : ENNReal}
  [Fact (1 ≤ q)] {r : ℝ}

open Module

end GradientDilation

end TauCeti
