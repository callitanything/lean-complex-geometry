/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/FinInsertNth.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of coordinate insertion and of homogeneous ratios

Inserting a coordinate into a tuple, `x ↦ Fin.insertNth i (f x) (g x)`, is as smooth as its
inputs; this is the differentiable counterpart of Mathlib's `Continuous.finInsertNth`.

As a consequence, the homogeneous-ratio maps
`z ↦ (Fin.insertNth i c z (j.succAbove k) / Fin.insertNth i c z j)_k` are smooth, indeed
analytic, wherever the denominator is nonzero, for coordinates in any normed division algebra
over the base field. For `c = 1` these are the transition maps between the standard affine charts
of projective space, so this file supplies the smoothness of every atlas of projective space
built from homogeneous ratios.
-/

public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : ℕ} {r : ℕ∞ω}

/-- Inserting a coordinate into a tuple preserves smoothness: if `f` and `g` are `C^r`, then so
is `x ↦ Fin.insertNth i (f x) (g x)`. -/
theorem ContDiff.finInsertNth {F : Fin (n + 1) → Type*} [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace 𝕜 (F j)] (i : Fin (n + 1)) {f : E → F i}
    {g : E → ∀ j : Fin n, F (i.succAbove j)} (hf : ContDiff 𝕜 r f) (hg : ContDiff 𝕜 r g) :
    ContDiff 𝕜 r fun x ↦ i.insertNth (f x) (g x) := by
  refine contDiff_pi.2 fun j ↦ ?_
  induction j using i.succAboveCases with
  | x => simpa using hf
  | p j => simpa using contDiff_pi.1 hg j

namespace Fin

variable {𝕜' : Type*} [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

end Fin
