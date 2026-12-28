/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/LogDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Analytic logarithmic derivatives

The logarithmic derivative of an analytic function is analytic where the function is nonzero.
The variable and value fields may differ; the value field is complete.

The logarithmic derivative of the derivative, `logDeriv (deriv f) = f'' / f'` (the pre-Schwarzian
derivative of `f`), is unchanged by an affine normalisation `w ↦ (w - c) / b` of the target:
`TauCeti.logDeriv_deriv_sub_div_const`.
-/

public section

/-- The logarithmic derivative is analytic wherever the function is analytic and nonzero. -/
@[fun_prop]
protected theorem AnalyticAt.logDeriv {𝕜 𝕝 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝] [CompleteSpace 𝕝]
    {f : 𝕜 → 𝕝} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hx : f x ≠ 0) :
    AnalyticAt 𝕜 (logDeriv f) x :=
  hf.deriv.div hf hx

namespace TauCeti

end TauCeti
