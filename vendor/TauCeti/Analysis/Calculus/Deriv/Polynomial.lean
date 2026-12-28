/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Deriv/Polynomial.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Wronskian
-- Proof-only: the quotient rule.
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Iterated derivatives of polynomial functions and Taylor polynomials of rational functions

The `n`-th derivative of the function `x ↦ p.eval x` is the function of the `n`-th formal
derivative of `p`. Where `Q` does not vanish, the derivative of the rational function `P / Q` is
`W(Q, P) / Q²`, for `W(Q, P) = Q P' - Q' P` the Wronskian.

If `Q a ≠ 0`, the rational function `P / Q` is smooth near `a`. Its Taylor polynomial `T` of
order `m` at `a` is characterized algebraically by `T * Q ≡ P` modulo `(X - a) ^ m`. This
congruence is how analytic Taylor coefficients enter polynomial identities, for example the
partial-fraction expansion of a rational function with a pole of order `m` at `a`.

## Main results

* `Polynomial.iteratedDeriv`: the iterated derivative of a polynomial function.
* `Polynomial.iteratedDerivWithin`: the same within a set with unique derivatives.
* `TauCeti.derivWithin_eq_eval_derivative_of_eqOn`: a function agreeing with a polynomial on a
  set with unique derivatives has the polynomial derivative there, including at the endpoints of
  an interval.
* `Polynomial.hasDerivAt_eval_div_eval`: the quotient rule `(P / Q)' = W(Q, P) / Q²`.
* `Polynomial.differentiableOn_eval_div_eval`: a polynomial quotient `p / q` is differentiable on
  any set where `q` does not vanish.

* `Polynomial.iteratedDeriv_eval_zero`: its value at `0` is `n !` times the coefficient of
  degree `n`.
* `Polynomial.iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq`: the Taylor coefficients at
  `0` of a function agreeing near `0` with a polynomial are its coefficients.
* `Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul`: `(X - a) ^ m` divides `P - T * Q`,
  where `T` is the order-`m` Taylor polynomial of `P / Q` at `a`.
-/

public section

open Finset Nat

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A rational function `p / q` of polynomials is differentiable on any set where `q` does not
vanish. -/
theorem differentiableOn_eval_div_eval {p q : 𝕜[X]} {s : Set 𝕜}
    (hq : ∀ z ∈ s, q.eval z ≠ 0) :
    DifferentiableOn 𝕜 (fun z ↦ p.eval z / q.eval z) s :=
  p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq

variable [CharZero 𝕜]

end Polynomial

namespace TauCeti

open Polynomial Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

end TauCeti
