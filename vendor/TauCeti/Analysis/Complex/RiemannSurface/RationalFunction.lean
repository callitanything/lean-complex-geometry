/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/RationalFunction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.FactorizedRational
import TauCeti.Topology.Sets.Opens

/-!
# The meromorphic functions on the Riemann sphere are the rational functions

The coordinate `z` of the Riemann sphere `OnePoint ℂ`, that is the identity map, is a meromorphic
function with a simple pole at `∞` (`TauCeti.RiemannSurface.MeromorphicFunction.coordinate`). A
polynomial `p` evaluated at it is the meromorphic function whose value at a finite point `z` is
`p(z)`, and it vanishes identically only when `p = 0`. So evaluation at the coordinate extends to
the field of rational functions, and this file shows that it is an isomorphism of `ℂ`-algebras

```text
ℂ(X) ≃ₐ[ℂ] M(OnePoint ℂ),        X ↦ z
```

(`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`): every meromorphic function on the
Riemann sphere is a rational function of the coordinate.

Surjectivity is the classical argument with the divisor. A nonzero meromorphic function `f` on the
sphere has finitely many zeros and poles, since the sphere is compact. On `ℂ` its finite part is
therefore the product of `∏ (z - u) ^ d(u)`, over its finitely many zeros and poles `u` with
`d(u)` the order of `f` at `u`, and an analytic function `g` without zeros
(`MeromorphicOn.extract_zeros_poles`). The quotient `G` of `f` by the rational function
`∏ (z - u) ^ d(u)` is then finite and nonzero at every point of `ℂ`. If `G` is finite at `∞` it
has no poles, and if `G` has a pole at `∞` then `1 / G` has none; in both cases the maximum
principle on the compact sphere
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_algebraMap_eq_of_forall_ne_infty`) shows that
`G` is constant, so `f` is rational.

This identifies the field of meromorphic functions on the sphere with the rational function field
`ℂ(t)`, the base field over which the meromorphic functions on a compact Riemann surface with a
nonconstant holomorphic map to the sphere are studied algebraically.

## Main definitions

* `TauCeti.RiemannSurface.MeromorphicFunction.coordinate`: the coordinate `z` of the Riemann sphere
  as a meromorphic function.
* `TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`: the isomorphism of `ℂ`-algebras
  between the rational functions over `ℂ` and the meromorphic functions on the Riemann sphere,
  sending `X` to the coordinate.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.aeval_coordinate_apply_coe`: a polynomial evaluated
  at the coordinate takes the value `p(z)` at a finite point `z`.
* `TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe`: the meromorphic function of
  a rational function `r` takes the value `r(z)` at every finite point `z` at which the denominator
  of `r` does not vanish.
* `TauCeti.RiemannSurface.MeromorphicFunction.exists_ne_zero_apply_eq_zero`: every point of the
  Riemann sphere is a zero of a nonzero meromorphic function.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, Theorem 2.9 (the meromorphic functions on the Riemann sphere are the rational functions).
* Ernesto Girondo and Gabino González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012,
  Proposition 1.26.
-/

public noncomputable section

open Filter Function OnePoint Polynomial Set Topology

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### The coordinate and polynomials -/

/-- The coordinate `z` of the Riemann sphere: the identity map of `OnePoint ℂ`, as a meromorphic
function. It has a simple pole at `∞`. -/
def coordinate : MeromorphicFunction (OnePoint ℂ) where
  toFun := id
  mdifferentiable' := mdifferentiable_id
  ne_infty' h := OnePoint.coe_ne_infty (0 : ℂ) (congrFun h ((0 : ℂ) : OnePoint ℂ))

@[simp]
theorem coordinate_apply (x : OnePoint ℂ) : coordinate x = x :=
  (rfl)

/-- The sphere coordinate is not the zero meromorphic function. -/
@[simp]
theorem coordinate_ne_zero : coordinate ≠ 0 := by
  intro h
  have := congrArg (fun g : MeromorphicFunction (OnePoint ℂ) ↦ g (1 : ℂ)) h
  simp at this

/-- The finite part of the sphere coordinate is the affine chart. -/
@[simp]
theorem finitePart_coordinate : coordinate.finitePart = (affineChart : OnePoint ℂ → ℂ) := by
  funext x
  simp [finitePart_def]

/-! ### Every meromorphic function on the sphere is rational -/

/-! ### Zeros -/

end TauCeti.RiemannSurface.MeromorphicFunction
