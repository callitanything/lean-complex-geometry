/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Basic/ENNReal/Real.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.Real.Pointwise

/-!
# `ENNReal.ofReal` of positive parts, differences, and suprema of maxima

Because `ENNReal.ofReal` vanishes on `(-∞, 0]`, it absorbs the positive part
(`ENNReal.ofReal_posPart`), and for `p > 1` it preserves the Hölder conjugate ratio `p / (p - 1)`
(`ENNReal.ofReal_div_sub_one`). For `0 ≤ q ≤ p`, `ENNReal.ofReal` splits `p` into `p - q` and `q`.
With `p = 1` and `q = θ`, this says that the interpolation weights `1 - θ` and `θ` sum to one in
`ℝ≥0∞`. In the other direction, `ENNReal.toReal` vanishes at `∞`, so an exponent `q` with
`0 < a * q.toReal` is finite, and `ENNReal.toReal` of `min 1 p` is positive for `p ≠ 0`; its
inverse minus one is the exponent `(1 / p - 1)₊`, written `(p⁻¹ - 1).toReal`. For finite `x` and
`y`, the sum `x - y + (y - x)` of the two truncated differences, one of which vanishes, is read in
`ℝ` as `|x.toReal - y.toReal|`. Apart from `∞` and `0`, every `y : ℝ≥0∞` is `ENNReal.ofReal b` for
some `b > 0`, which gives a case split for statements about `y` (`ENNReal.cases_top_zero_ofReal`).

For a class `P` of functions `α → ℝ`, the quantity
`⨆ (F : α → ℝ) (_ : P F), ENNReal.ofReal (⨆ x, F x)` in `ℝ≥0∞` is the supremum of the maxima of
the functions in the class. Capacities in symplectic geometry, such as the Hofer–Zehnder capacity
and its variants, are defined this way, and their conformality and symplectic invariance reduce to
the two facts here: the supremum scales with a rescaling of the class, and it is unchanged by a
reparametrization of the class along surjections.

## Main results

* `ENNReal.ofReal_posPart`: `ENNReal.ofReal (x⁺) = ENNReal.ofReal x`.
* `ENNReal.toNNReal_ofReal`: `(ENNReal.ofReal r).toNNReal = r.toNNReal`.
* `ENNReal.ofReal_div_sub_one`:
  `ENNReal.ofReal (p / (p - 1)) = ENNReal.ofReal p / (ENNReal.ofReal p - 1)` for `1 < p`.
* `ENNReal.ne_top_of_pos_mul_toReal`: `q ≠ ∞` whenever `0 < a * q.toReal`.
* `ENNReal.toReal_min_one_pos`: `0 < (min 1 p).toReal` for `p ≠ 0`.
* `ENNReal.toReal_min_one_inv_sub_one`: `(min 1 p).toReal⁻¹ - 1 = (p⁻¹ - 1).toReal` for `p ≠ 0`.
* `ENNReal.toReal_sub_add_sub_eq_abs`: `(x - y + (y - x)).toReal = |x.toReal - y.toReal|` for
  finite `x` and `y`.
* `ENNReal.iSup_ofReal_min_natCast`:
  `⨆ n : ℕ, ENNReal.ofReal (min x n) = ENNReal.ofReal x`.
* `ENNReal.cases_top_zero_ofReal`: a statement about every `y : ℝ≥0∞` follows from the cases
  `y = ∞`, `y = 0` and `y = ENNReal.ofReal b` with `b > 0`.
* `TauCeti.ofReal_sub_add_ofReal`: `ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p`
  for `0 ≤ q ≤ p`.
* `TauCeti.le_ofReal_inv_add_mul_of_add_le`: if `a + b ≤ V` and `b ≥ ω V`, then
  `a ≤ (1 + ω)⁻¹ V`.
* `TauCeti.ofReal_mul_ofReal_add_ofReal_mul_ofReal`: `ENNReal.ofReal` folds
  `D * (s + r * F)` for `0 ≤ s, r, F`.
* `TauCeti.le_ofReal_mul_add_ofReal_mul_top`: `D * (s + r * ∞)` is `∞` for `D, r > 0`.
* `TauCeti.iSup₂_ofReal_iSup_eq_ofReal_mul`: if the class `Q` consists of the `c • F` with `F`
  in `P`, for `c > 0`, then the supremum for `Q` is `c` times that for `P`.
* `TauCeti.iSup₂_ofReal_iSup_eq_of_comp`: classes related by composition with surjections have
  the same supremum of maxima.
-/

public section

open scoped ENNReal

namespace ENNReal

end ENNReal

namespace TauCeti

variable {α β : Type*}

/-- For `0 ≤ q ≤ p`, `ENNReal.ofReal` adds `p - q` and `q` back up to `p`. -/
@[simp]
theorem ofReal_sub_add_ofReal {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hqp) hq, sub_add_cancel]

end TauCeti
