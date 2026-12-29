/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/ExteriorPower/Square.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Recognizing a second exterior power

An alternating bilinear map `ω : M → M → N` induces, by the universal property of the exterior
power, a linear map `⋀²M → N` sending `x ∧ y` to `ω x y`. This file records when that map is an
isomorphism: if `M` has a basis `b` indexed by a linearly ordered type and the values
`ω (b i) (b j)` for `i < j` form a basis of `N`, then `⋀²M ≃ N`.

This is how a module presented by a basis of "brackets" of basis vectors, such as the degree-one
piece of the graded Lie algebra of a free group, is identified with an exterior square without
comparing the index set `{(i, j) | i < j}` with Mathlib's index set of two-element subsets.

## Main definitions

* `exteriorPower.wedgeTwo`: the projection from the binary tensor square to the exterior square.
* `LinearMap.IsAlt.exteriorSquareEquiv`: the isomorphism `⋀²M ≃ N` induced by an alternating
  bilinear map carrying the ordered pairs of a basis of `M` to a basis of `N`.

## Main results

* `LinearMap.IsAlt.exteriorSquareEquiv_ιMulti`: the isomorphism sends `x ∧ y` to `ω x y`.
* `LinearMap.IsAlt.exteriorSquareEquiv_symm_apply`: its inverse sends the basis vector indexed by
  `i < j` to `b i ∧ b j`.
* `exteriorPower.ιMulti_two_add_left`, `exteriorPower.ιMulti_two_add_right`,
  `exteriorPower.ιMulti_two_smul_left`, `exteriorPower.ιMulti_two_smul_right`,
  `exteriorPower.ιMulti_two_neg_left`, `exteriorPower.ιMulti_two_neg_right`,
  `exteriorPower.ιMulti_two_sub_right`,
  `exteriorPower.ιMulti_two_swap`, and `exteriorPower.ιMulti_two_self`: the wedge `u ∧ w` of two
  vectors is bilinear and alternating.
* `exteriorPower.ιMulti_two_swap_of_lt` and `exteriorPower.ιMulti_two_comp`: wedges of two
  vectors of a family, normalized to increasing order and written as vectors of length two.
* `exteriorPower.linearMap_ext_ιMulti_two`: linear maps out of `⋀²M` are determined on pure wedges
  `u ∧ v`.
-/

public section

open scoped TensorProduct

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The wedge `u ∧ w` is additive in `w`. -/
theorem ιMulti_two_add_right (u w w' : M) :
    ιMulti R 2 ![u, w + w'] = ιMulti R 2 ![u, w] + ιMulti R 2 ![u, w'] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, mul_add]

/-- The wedge `u ∧ w` is homogeneous in `w`. -/
theorem ιMulti_two_smul_right (u w : M) (c : R) :
    ιMulti R 2 ![u, c • w] = c • ιMulti R 2 ![u, w] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

end exteriorPower

namespace LinearMap.IsAlt

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [LinearOrder ι] {ω : M →ₗ[R] M →ₗ[R] N}

end LinearMap.IsAlt
