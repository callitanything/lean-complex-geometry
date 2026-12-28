/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/LinearIsometryEquiv/Determinant.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Determinants of linear isometries

The determinant of a product of linear isometries is the product of their determinants
(`LinearIsometryEquiv.det_toLinearEquiv_mul`).

On a free module of rank one, every endomorphism is multiplication by its determinant. So a linear
isometry of such a space is the identity when its determinant is `1`, and negation when its
determinant is `-1`. Over the reals, the determinant of a linear isometry of a one-dimensional
space has absolute value `1`, so these are the only two linear isometries.

## Main results

* `LinearIsometryEquiv.det_toLinearEquiv_mul`: the determinant is multiplicative on linear
  isometries.
* `LinearIsometryEquiv.eq_refl_of_det_eq_one`, `LinearIsometryEquiv.eq_neg_of_det_eq_neg_one`: on
  a free module of rank one, these are the linear isometries of determinant `1` and `-1`.
* `LinearIsometryEquiv.eq_refl_or_eq_neg`: the only linear isometries of a one-dimensional real
  normed space are the identity and negation.
* `OrthonormalBasis.det_equiv_refl`: the linear isometry carrying an orthonormal basis `b` to an
  orthonormal basis `c` has determinant `det_b c`.
-/

public section

namespace LinearIsometryEquiv

section FinrankOne

variable {R E : Type*} [CommRing R] [SeminormedAddCommGroup E] [Module R E] [Module.Free R E]
  (hE : Module.finrank R E = 1) {e : E ≃ₗᵢ[R] E}
include hE

end FinrankOne

end LinearIsometryEquiv

namespace OrthonormalBasis

/-- The linear isometry carrying an orthonormal basis `b` to an orthonormal basis `c` with the same
index type has determinant `det_b c`. -/
@[simp]
theorem det_equiv_refl {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b c : OrthonormalBasis ι 𝕜 E) :
    LinearMap.det (b.equiv c (Equiv.refl ι)).toLinearIsometry.toLinearMap = b.toBasis.det c := by
  rw [← c.coe_toBasis, ← Module.Basis.det_basis]
  exact congrArg LinearMap.det (b.toBasis.ext fun i ↦ by
    simpa using (b.toBasis.equiv_apply i c.toBasis (Equiv.refl ι)).symm)

end OrthonormalBasis
