/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicGeometry/WeilDivisor/FiniteSum.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Finsupp.Indicator
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# Finite sums of point divisors

This file adds an API for the effective Weil divisors represented by finitely supported
natural-number multiplicities and by named finite-set constructors. A finite collection of points
gives the divisor `Σ nₓ[x]`.

The API records the coefficient, support, degree, weighted degree, pushforward, and degree-zero
normal forms, and that `ofFinsupp` is injective with every effective divisor in its image.

No external mathematics is vendored; the proofs use Tau Ceti's `WeilDivisor.ofPoint`, `degree`,
`weightedDegree`, and `pushforward` API together with Mathlib's finite-sum lemmas.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X Y : Type*}

noncomputable section

/-! ### Finitely supported multiplicities -/

/-! ### Named finite-set constructors -/

/-- The Weil divisor supported on a finite set with prescribed natural multiplicities. -/
noncomputable def ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) : WeilDivisor X :=
  Finsupp.indicator s (fun x _ => (m x : ℤ))

/-- Coefficients of the named finite-set divisor with prescribed multiplicities. -/
@[simp]
lemma coeff_ofFinsetWithMultiplicity [DecidableEq X] (s : Finset X) (m : X → ℕ) (x : X) :
    coeff (ofFinsetWithMultiplicity s m : WeilDivisor X) x = if x ∈ s then m x else 0 := by
  simp [ofFinsetWithMultiplicity, coeff, Finsupp.indicator_apply]

/-- The named finite-set divisor with multiplicities is the corresponding finite sum of point
divisors. -/
lemma ofFinsetWithMultiplicity_eq_sum (s : Finset X) (m : X → ℕ) :
    ofFinsetWithMultiplicity s m = ∑ x ∈ s, (m x : ℤ) • ofPoint x := by
  refine (Finsupp.indicator_eq_sum_single s fun x => (m x : ℤ)).trans ?_
  simp only [single_eq_zsmul_ofPoint]

/-- The degree of a named finite-set divisor with multiplicities is the sum of the
multiplicities. -/
@[simp]
lemma degree_ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) :
    degree (ofFinsetWithMultiplicity s m : WeilDivisor X) = ∑ x ∈ s, (m x : ℤ) := by
  classical
  simp [ofFinsetWithMultiplicity_eq_sum]

/-! ### Named coefficient-one finite-set constructors -/

end

end WeilDivisor

end AlgebraicGeometry

end TauCeti
