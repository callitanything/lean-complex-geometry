/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/FDeriv/Pi/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.PiCurry

/-!
# Differentiability of the coordinate slices of a function on a product

A function `f` on a finite product `∀ i, E i` which is differentiable at `y` is differentiable in
each variable separately: the slice `x ↦ f (update y i x)` through `y` in the `i`-th coordinate is
differentiable at `y i`.

Conversely, for a finite family of functions `φ i : 𝕜 → 𝕜`, the *separated sum*
`z ↦ ∑ i, φ i (z i)` on `ι → 𝕜` has derivative `∑ i, φ i' (y i) • dzᵢ` at `y`, so its critical
points are the points whose coordinates are critical points of the summands. The *separated
product* `z ↦ ∏ i, φ i (z i)`, such as a multivariable Hermite function, has partial derivative in
the `i`-th variable the separated product with the `i`-th factor replaced by its derivative.

## Main declarations

* `DifferentiableWithinAt.comp_update`: the slice of a function differentiable within a set, within
  any set of coordinates which `update y i` maps into it.
* `DifferentiableAt.comp_update`: the slice of a function differentiable at a point.
* `TauCeti.hasFDerivAt_sum_comp_eval`, `TauCeti.fderiv_sum_comp_eval`: the derivative of a
  separated sum.
* `TauCeti.fderiv_sum_comp_eval_eventuallyEq`: the same formula for the derivative near a point at
  which the summands are continuously differentiable.
* `TauCeti.fderiv_sum_comp_eval_eq_zero_iff`: the critical points of a separated sum.
* `TauCeti.sum_smul_proj_apply`: the covector `∑ i, a i • dzᵢ` is `v ↦ a ⬝ᵥ v`.
* `TauCeti.sum_apply_single_smul_proj`: every covector `L` on `ι → 𝕜` is `∑ i, L eᵢ • dzᵢ`.
* `TauCeti.fderiv_sum_apply_single`: the partial derivatives of the coordinate sum are all `1`.
* `TauCeti.hasFDerivAt_prod_comp_eval`, `TauCeti.fderiv_prod_comp_eval_apply_single`: the derivative
  of a separated product `z ↦ ∏ i, φ i (z i)`, whose partial derivative in the `i`-th variable
  replaces the `i`-th factor by its derivative.
* `TauCeti.fderiv_prod_apply_single`: the partial derivatives of the coordinate product.
* `TauCeti.fderiv_apply_single_eq_of_comp_swap`: a function invariant under swapping two
  coordinates has equal partial derivatives in them at points where these coordinates agree.
* `TauCeti.fderiv_comp_perm_apply_single`, `TauCeti.prod_fderiv_comp_perm_apply_single`: the
  partial derivatives of a function locally invariant under a permutation of coordinates permute
  with the point, so their product is invariant.

The derivative of coordinate replacement is the identity derivative with one row replaced
(`HasFDerivAt.update_self`). Its scalar instance is adapted from
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/CoordinateChange.lean`.
-/

public section

open Filter Function Topology ContinuousLinearMap

namespace TauCeti

section Update

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : (∀ i, E i) → F} {y : ∀ i, E i}

end Update

section SumCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

end SumCompEval

section ProdCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {φ : ι → 𝕜 → 𝕜}
  {y : ι → 𝕜}

end ProdCompEval

section Swap

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [Finite ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end Swap

end TauCeti

/-- The derivative of a map that replaces one coordinate of its argument by a scalar or
coordinate-valued function is obtained by replacing that row of the identity derivative. -/
theorem HasFDerivAt.update_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    (i : ι) {w : (∀ j, E j) → E i} {w' : (∀ j, E j) →L[𝕜] E i} {x : ∀ j, E j}
    (hw : HasFDerivAt w w' x) :
    HasFDerivAt (fun x ↦ Function.update x i (w x))
      (ContinuousLinearMap.pi (Function.update (fun j ↦
        (ContinuousLinearMap.proj j : (∀ k, E k) →L[𝕜] E j)) i w')) x := by
  let := Fintype.ofFinite ι
  refine hasFDerivAt_pi'' fun j ↦ ?_
  rw [ContinuousLinearMap.proj_pi]
  rcases eq_or_ne j i with rfl | hji
  · simpa using hw
  · simpa [Function.update_apply, hji] using hasFDerivAt_apply (𝕜 := 𝕜) j x
