/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Matrix/ContDiff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Smooth matrix products

The rules for products of smooth matrix and vector families use the usual finite-product norms
and support smooth paths assembled from elementary matrices. The Frobenius-norm section proves
smoothness of rectangular matrix multiplication and of the Gram map of a fixed form, as used in
the smoothness of the frame projector.
-/

public section

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

variable {𝕜 R E : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {k : ℕ∞ω}

/-- The product of two smooth matrix families is smooth. -/
@[fun_prop]
theorem ContDiff.matrix_mul {f : E → Matrix m n R} {g : E → Matrix n p R}
    (hf : ContDiff 𝕜 k f) (hg : ContDiff 𝕜 k g) :
    ContDiff 𝕜 k (fun x => f x * g x) := by
  refine contDiff_pi' fun i => contDiff_pi' fun j => ?_
  simp only [Matrix.mul_apply]
  fun_prop

section Frobenius

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m] {k : ℕ∞ω}

end Matrix

end Frobenius
