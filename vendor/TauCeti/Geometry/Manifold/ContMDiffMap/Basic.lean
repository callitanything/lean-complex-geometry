/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiffMap/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Basic lemmas on bundled `C^n` maps

This file evaluates Mathlib's basic bundled `C^n` maps (`ContMDiffMap.id`, `ContMDiffMap.const`,
`ContMDiffMap.fst`, `ContMDiffMap.snd`, and `ContMDiffMap.prodMk`) pointwise, and defines the
`C^n` function `e^{t f}` of a real `C^n` function `f` (`ContMDiffMap.expMul`), with inverse
`e^{-t f}` (`ContMDiffMap.expMul_mul_expMul_neg`). A continuous map is a `C⁰` map
(`ContMDiffMap.ofContinuous`), with the order written as the cast of the natural number `0`, and a
`C^n` map between normed spaces is a bundled `C^n` map (`ContMDiffMap.ofContDiff`). For `n ≠ 0`,
the derivative of a composite of bundled `C^n` maps is the composite of their derivatives
(`ContMDiffMap.mfderiv_comp`).
-/

public section

open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- A `C^n` map between normed spaces, as a `C^n` map for their model structures. -/
def ofContDiff (f : E → E') (hf : ContDiff 𝕜 n f) : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, E'), E'⟯ :=
  ⟨f, hf.contMDiff⟩

@[simp]
theorem coe_ofContDiff (f : E → E') (hf : ContDiff 𝕜 n f) : ⇑(ofContDiff f hf) = f :=
  (rfl)

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

end Exp

end ContMDiffMap
