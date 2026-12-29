/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Pow/Scaling.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers of a ratio of radii

Scaling arguments compare a quantity on a ball of radius `r` with the same quantity on a larger
ball of radius `R`, and the comparison is expressed through real powers of the ratio `r / R`.
This file collects the rearrangements of such powers that these arguments need, together with
comparisons of powers of two comparable quantities, such as a time and a time step.

* A power of `r` is a power of `r / R` times a power of `R`. So a bound `c R^a ≤ M` on a
  dimensionless constant gives `r^{2a} c² ≤ (r / R)^{2a} M²`, and a bound `c² R^{d+2a} ≤ V` gives
  `r^{2a} c² r^d ≤ V (r / R)^{d+2a}`.
* For `b ≤ a`, such a quantity also decays like `(r / R)^{d+2b}`, with the constant
  `(R^{a-b} c)² R^{d+2b}`.
* A power `(r / R)^γ` of the ratio splits as `R^{-γ} r^γ`, and shrinking the outer radius by a
  factor `θ` multiplies it by `θ^{-γ}`.
* The dilation `t ↦ (B / A) t` rescales the weighted truncation `t ^ (-θ) min A (t B)` to
  `A ^ (1 - θ) B ^ θ` times `s ^ (-θ) min 1 s` at `s = t (B / A)`
  (`Real.rpow_neg_mul_min_eq`).
* Shrinking a radius `R` to `R / N`, `N ≥ 1`, costs at most a factor `N` in `R^{-α}` for `α ≤ 1`.
* A bound `βR ≤ σλ` on a dimensionless ratio gives `(1 + (βR/λ)²)ⁿ ≤ (1 + σ²)ⁿ`.
* A constant of the form `(R^{d/2+a} Q)²`, which is the natural scale of an `L²` quantity on a
  ball of radius `R` in dimension `d`, equals `R^d (R^a Q)²` and bounds `c² R^{d+2a}` for
  `0 ≤ c ≤ Q`. So for `b ≤ a` and `R^{a-b} c ≤ Q`, a quantity `r^{2a} c² r^d` of order
  `r^{d+2a}` is at most `(R^{d/2+b} Q)² (r / R)^{d+2b}`.
* For `0 ≤ p` and `0 ≤ h`, a nonnegative quantity `r ≤ A h` has `r ^ p ≤ A ^ p h ^ p`. This is
  how, in a temporal Hölder estimate with exponent `p`, a time at most `A` times the time step `h`
  is bounded by a multiple of `h ^ p`. Consequently, if two points `x` and `y` of a pseudometric
  space lie within `c t ^ p` and `c t' ^ p` of a common point, with `0 ≤ c`, `0 ≤ p`,
  `0 ≤ t ≤ A h` and `0 ≤ t' ≤ h`, then `dist x y ≤ (A ^ p + 1) c h ^ p`.
* For every real exponent `s`, a quantity `x` with `a y ≤ x ≤ b y`, `0 < a` and `0 ≤ y` has
  `x ^ s ≤ max (a ^ s) (b ^ s) y ^ s`. For `0 < y`, so that `a ≤ b`, the factor is `b ^ s` for
  `s ≥ 0` and `a ^ s` for `s ≤ 0`; for `y = 0` the hypotheses force `x = 0`, and `b` is
  unconstrained. At `y = 1` this bounds a power on an interval `[a, b]` by its larger endpoint
  value; so for `t ∈ [a, b]` a nonnegative `y` is at most `max (a ^ c) (b ^ c) t ^ (-c) y`
  (`Real.le_max_rpow_mul_rpow_neg_mul`). For `a = 1 / 2` and `b = 2` it gives
  `TauCeti.rpow_le_two_rpow_abs_mul`: `y ^ p ≤ 2 ^ |p| x ^ p` for `x / 2 ≤ y ≤ 2 x` and every
  real `p`. On a dyadic interval `[2 ^ (-(k + 1)), 2 ^ (-k)]` it compares the weight
  `t ^ (-s)` with its values `2 ^ (k s)` and `2 ^ ((k + 1) s)` at the two ends, up to the factor
  `2 ^ |s|` (`TauCeti.rpow_neg_le_two_rpow_abs_mul_two_rpow_mul`,
  `TauCeti.two_rpow_add_one_mul_le_two_rpow_abs_mul_rpow_neg`).
* If `δ ^ β` is bounded for `0 < δ ≤ 1`, then `0 ≤ β` (`Real.nonneg_of_forall_rpow_le`): a
  scaling argument that only has small scales bounds an exponent from one side.
-/

public section

namespace Real

/-- Powers of comparable quantities are comparable: if `a y ≤ x ≤ b y` with `0 < a` and
`0 ≤ y`, then `x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s` for every real exponent `s`. For `0 < y` the
hypotheses give `a ≤ b`, so the maximum is `b ^ s` for `s ≥ 0` and `a ^ s` for `s ≤ 0`. For
`y = 0` they force `x = 0` and leave `b` unconstrained. -/
theorem rpow_le_max_mul_rpow {a b x y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hax : a * y ≤ x)
    (hxb : x ≤ b * y) (s : ℝ) : x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s := by
  rcases hy.eq_or_lt with rfl | hy
  · -- For `y = 0` the hypotheses force `x = 0`.
    obtain rfl : x = 0 := le_antisymm (by simpa using hxb) (by simpa using hax)
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [zero_rpow hs]
  have hb : 0 ≤ b := by
    by_contra hb
    nlinarith [mul_pos ha hy]
  rcases le_total 0 s with hs | hs
  · calc x ^ s ≤ (b * y) ^ s := rpow_le_rpow (by nlinarith [mul_pos ha hy]) hxb hs
      _ = b ^ s * y ^ s := mul_rpow hb hy.le
      _ ≤ max (a ^ s) (b ^ s) * y ^ s := by
          gcongr
          exact le_max_right _ _
  · calc x ^ s ≤ (a * y) ^ s := rpow_le_rpow_of_nonpos (mul_pos ha hy) hax hs
      _ = a ^ s * y ^ s := mul_rpow ha.le hy.le
      _ ≤ max (a ^ s) (b ^ s) * y ^ s := by
          gcongr
          exact le_max_left _ _

end Real

namespace TauCeti

end TauCeti
