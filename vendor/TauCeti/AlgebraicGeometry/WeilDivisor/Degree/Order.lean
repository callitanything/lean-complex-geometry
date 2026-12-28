/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicGeometry/WeilDivisor/Degree/Order.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum

/-!
# Degree and the divisor order

This file records the monotonicity of the formal Weil-divisor degree maps with respect to the
coefficientwise order.  If `D ≤ E`, then the effective difference `E - D` has nonnegative
weighted degree whenever the weights are nonnegative, so `weightedDegree w D ≤ weightedDegree w E`.
With positive weights this becomes strict unless `D = E`, and equality of degrees under a
coefficientwise inequality forces equality of divisors.

These are the order-theoretic counterpart of the effective-divisor positivity API. No external
mathematics is vendored; the proofs reuse Tau Ceti's `WeilDivisor.Order` API and Mathlib's
ordered-additive-group lemmas.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X : Type*}

/-! ### Weighted degree -/

/-- With nonnegative weights on the support of the difference, a coefficientwise increase does
not decrease weighted degree. -/
lemma weightedDegree_le_of_le_of_nonneg_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hw : ∀ x ∈ (E - D).support, 0 ≤ w x) :
    weightedDegree w D ≤ weightedDegree w E := by
  simpa only [map_sub, sub_nonneg] using weightedDegree_nonneg hw (sub_nonneg.mpr hDE)

/-- With nonnegative weights, weighted degree is monotone for the coefficientwise divisor
order. -/
lemma weightedDegree_le_of_le {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) {D E : WeilDivisor X}
    (hDE : D ≤ E) : weightedDegree w D ≤ weightedDegree w E :=
  weightedDegree_le_of_le_of_nonneg_on_support hDE fun x _ => hw x

/-! ### Unweighted degree -/

/-- The unweighted degree is monotone for the coefficientwise divisor order. -/
lemma degree_le_of_le {D E : WeilDivisor X} (hDE : D ≤ E) : degree D ≤ degree E := by
  simpa [weightedDegree_one_eq_degree] using
    weightedDegree_le_of_le (w := fun _ : X => (1 : ℤ)) (fun _ => zero_le_one) hDE

/-! ### Inclusion–exclusion at the level of degrees -/

namespace EffectiveDivisorOfDegree

variable {d e : ℕ}

end EffectiveDivisorOfDegree

end WeilDivisor

end AlgebraicGeometry

end TauCeti
