/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Sqrt.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The principal square root and the slit plane

The principal square root has nonnegative real part, and its real part is strictly positive
exactly on the slit plane. These facts control the branches in algebraic transformations
involving sums of principal roots. The file also records the values `√i = e^{π i / 4}` and
`√(-i τ) = (√i)⁻¹ √τ` for `τ` in the open upper half-plane, the half-power
`(c i) ^ (1 / 2) = √|c| e^{π i sgn(c) / 4}` of a real multiple of `i`
(`Complex.ofReal_mul_I_cpow_one_half`), the splitting `√(r z) = √r √z`
for real `r ≥ 0` and the identification of the real square root of `x ≥ 0` with the complex
half-power `x ^ (1 / 2)` (also for numerals, `Complex.ofNat_cpow_one_half`), records that the
real square root of a nonnegative real, cast to `ℂ`, squares back to it, proves the negation
law `Complex.sqrt_neg` and inversion product law `Complex.sqrt_inv_mul_sqrt`, and packages the
principal square root of a nonzero complex number as a unit, `Complex.sqrtUnit`. On the open
upper half-plane the principal square root lies in the open first quadrant
(`Complex.sqrt_re_pos_iff`, `Complex.sqrt_im_pos`). A complex unit of absolute value one has a
square root of absolute value one, `Complex.exists_sq_eq_and_star_mul_self_eq_one`.

The real square root of a positive real, cast to `ℂ`, is nonzero, and that of a nonnegative
real `x` squares to `x` (`Complex.sq_ofReal_sqrt`, and `Complex.sq_ofReal_sqrt_two`,
`Complex.sq_ofReal_sqrt_three` at `x = 2, 3`; for a natural number `n`,
`Complex.mul_self_ofReal_sqrt_natCast`), so its inverse squares to `x⁻¹`
(`Complex.inv_ofReal_sqrt_mul_self`). Together with `1 + i ≠ 0` (`Complex.one_add_I_ne_zero`),
these at `x = 2` are the arithmetic facts behind `e^{π i / 4} = (1 + i) / √2`. It also follows
that `i√x` squares to `-x` (`Complex.I_mul_ofReal_sqrt_sq`).
-/

public section

open scoped Real

namespace Complex

/-- The principal square root has positive real part exactly on the slit plane. -/
@[simp]
theorem sqrt_re_pos_iff (z : ℂ) : 0 < (sqrt z).re ↔ z ∈ slitPlane := by
  rw [sqrt, cpow_inv_two_re, Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num),
    mem_slitPlane_iff_not_le_zero, ← neg_re_eq_norm]
  have h := (neg_le_abs z.re).trans (abs_re_le_norm z)
  constructor
  · intro hz heq
    linarith
  · intro hz
    have hlt := lt_of_le_of_ne h hz
    linarith

/-- The principal half-power `z ^ (1 / 2)` has positive real part exactly on the slit plane. -/
theorem cpow_one_half_re_pos_iff (z : ℂ) : 0 < (z ^ (1 / 2 : ℂ)).re ↔ z ∈ slitPlane := by
  simpa only [sqrt, one_div] using sqrt_re_pos_iff z

end Complex
