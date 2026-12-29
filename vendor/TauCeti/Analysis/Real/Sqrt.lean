/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Analysis/Real/Sqrt.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
# Elementary square-root identities and inequalities

For `0 ≤ a`, multiplying by `(√a)⁻¹` and squaring divides the square by `a`:
`((√a)⁻¹ * x) ^ 2 = x ^ 2 / a`. This is the change of variables `x ↦ (√a)⁻¹ * x` that turns the
kernel `1 + x ^ 2 / a` into `1 + y ^ 2`. A square factor comes out of a square root as its
absolute value: `√(x ^ 2 * y) = |x| * √y`, so a nonnegative factor `y` comes out against the
quotient by it: `√(x * y) = y * √(x / y)`. Conjugating `t` by `√(u / t)` recovers `u`.
Doubling the argument does not decrease the square root, with no sign hypothesis since `√x = 0`
for `x ≤ 0`. Taking square roots in a bound `Z ≤ (K² / r) (T + T')` gives
`√Z ≤ (K / √r) (√T + √T')`, with no sign condition on `T` or `T'`. Powers of `(√a)⁻¹` absorb
integer powers of `a`: `(√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2p)` for `a > 0` and `2p ≤ n`, the
normalisation that leaves a factor `(√N)⁻¹ ^ (n - 2p)` in a central limit theorem. For
`0 ≤ x` the square root commutes with natural powers, `√(x ^ n) = √x ^ n`, which turns a bound
in `√(q ^ n)` over a degree-`n` field extension into one in `√q ^ n`.

The rational square-root map `k ↦ 2√k / (1 + k)` has complementary square
`((1 - k) / (1 + k))²` and inverts `k ↦ (1 - √(1 - k²)) / (1 + √(1 - k²))` up to sign.
These identities are used by both kinds of complete elliptic integral in Landen's transformation.
For `|t| ≤ 1`, the square of `√(1 - t²)` is `1 - t²`; for any nonzero `t`, this square
is strictly less than `1`. In particular, whenever `|b| ≤ |a|`, squaring `√(1 - (b / a)²)`
recovers its argument, as needed for AGM evaluations. For `t ∈ (-1, 1)` the square root
`√(1 - t²)` itself is positive.
For `b > 0`, the square root `√(a / b)` is positive when `a > 0`, and conversely `a > 0` once
`√(a / b)` exceeds a nonnegative number; for `b = π` this is the radius of the disc of area `a`.

A real number `x` of the same sign as `c` is rescaled to `c` by the positive square of
`√(c / x)`. For `p ≤ 0` and `p ≤ q`, the ratio satisfies `√(q / p) ≤ 1`, and rescaling `p` by
the square of any `a ≥ √(q / p)` gives at most `q`. For `-√2 - 1 < t < √2 - 1`, completing
`(t + 1)² < 2` bounds the quadratic majorant `2 t + t² < 1`.

Whenever `0 ≤ a + b`, the inequality `√(ab) ≤ (a + b) / 2` holds (reducing to the AM–GM
inequality for nonnegative `a` and `b`, extending `NNReal.sqrt_mul_le_half_add` to `ℝ`). For
`p, q ≥ 0`, `2 √(p q - (r / 2)²) = p + q` exactly when `p = q` and `r = 0`, provided `r` vanishes
with `p`: the equality case of area at most energy for a Gram determinant. For
nonnegative `a` and `b`, the square of `√a - √b` expands to `a + b - 2√(ab)`. An eventually
nonnegative function tends to `0` along a filter exactly when its square root does, and any real
function exactly when its square does (`Real.tendsto_sq_nhds_zero_iff`).

The square root is subadditive and `1/2`-Hölder, `|√t - √s| ≤ √|t - s|`, so `HolderWith 1 (1/2)`
holds for `Real.sqrt`; it is `(2 √ε)⁻¹`-Lipschitz on `[ε, ∞)` for `ε > 0`, and two displacement
estimates compare the square-root and inverse-square-root functions with the identity near `1`.
These bounds control scalar spectral factors of positive operators close to the identity. They
rest on the factorisation `|√x - √y| (√x + √y) = |x - y|` for nonnegative `x` and `y`.

The modular `√(1 + t²) - 1` is at most `|t|` and `t² / 2` and is locally Lipschitz,
`t ↦ √(c + t²)` is `1`-Lipschitz for every `c ≥ 0`, and
`|t / √(t² + p)| ≤ 1` for `p ≥ 0`. The map `y ↦ y / √(1 - y²)` inverts `t ↦ t / √(1 + t²)`, and
`y ↦ √(1 - y²) / y` recovers `|t|` from `1 / √(1 + t²)`. For `d ≠ 0` and `0 ≤ c`, a square
factor cancels against its absolute value, `|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`, as in changes of
variables. For `p > 0` the substitution `t ↦ t + √(t² + p)` is positive and maps `ℝ` onto
`(0, ∞)`, and for `c > 0` the map `y ↦ y (√(y² + c) − y)` is strictly increasing on `ℝ`. For
`a ≥ 0`, `{x | x² ≤ a}` is the interval `[-√a, √a]`, and for every `a`, `{x | a ≤ x²}` is a union
of two rays. Finally, `c √u` tends to `0` as `u → 0` (and through positive values as `u → 0⁺` when
`c > 0`), `α / (β y + √(y² + c)) → 0` as `y → +∞` for `β ≠ -1`, and the forward difference
`√x (√(x + 1) - √x)` tends to `1/2` as `x → ∞`.

The natural floor of a square root is the integer square root of the natural floor:
`⌊√x⌋₊ = Nat.sqrt ⌊x⌋₊`, which extends Mathlib's `Real.nat_floor_real_sqrt_eq_nat_sqrt` from
natural numbers to real arguments. In particular `√2` has integer part `1` and fractional part
`√2 - 1`.

The positive square root of a positive real is a unit, `Real.sqrtUnit`, whose square is the
original number; this builds unit parameters from positive reals.

## Main results

* `Real.image_sub_sq_Icc`, `Real.mapsTo_sub_sq_Icc`: for `0 ≤ b`, the map `s ↦ T - s²`
  sends `[0, b]` onto `[T - b², T]`.
* `Real.forall_Ioo_sub_sq_of_forall_Icc`: a predicate holding on `[T - τ, T]` holds at
  `T - s²` for `s ∈ (0, √τ)`.
* `Real.inv_sqrt_mul_sq`, `Real.div_sqrt_sq`: `((√a)⁻¹ * x) ^ 2 = x ^ 2 / a` and
  `(x / √a) ^ 2 = x ^ 2 / a` for `0 ≤ a`.
* `Real.sqrt_sq_mul`, `Real.sqrt_mul_sq`: `√(x ^ 2 * y) = |x| * √y` and
  `√(x * y ^ 2) = √x * |y|`.
* `Real.sqrt_mul_eq_mul_sqrt_div`: `√(x * y) = y * √(x / y)` for `0 ≤ y`.
* `Real.sqrt_div_mul_mul_sqrt_div`: `√(u / t) * t * √(u / t) = u` for `0 ≤ u / t` and `t ≠ 0`.
* `Real.sqrt_mul_sqrt_of_mul_eq_one`: `√a * √a' = 1` for `0 ≤ a` and `a' * a = 1`.
* `Real.sqrt_le_sqrt_two_mul`: `√x ≤ √(2 * x)`.
* `Real.inv_sqrt_le_of_inv_sq_le`: `(√ρ)⁻¹ ≤ d` when `0 < d` and `(d ^ 2)⁻¹ ≤ ρ`.
* `Real.sqrt_div_le_sqrt_div_add_sqrt_div`: dividing by `p ≥ 0` preserves a square-root triangle
  inequality `√x ≤ √a + √b`.
* `Real.inv_sqrt_pow_mul_pow`: `(√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2p)` for `0 < a` and `2p ≤ n`.
* `Real.map_inv_sqrt_sq_mul`: a ring homomorphism `f` out of `ℝ` satisfies `f (√a)⁻¹ ^ 2 * f a = 1`.
* `Real.sqrt_pow`: `√(x ^ n) = √x ^ n` for `0 ≤ x`.
* `Real.sqrt_natCast_pow_self_pos`: `0 < √n ^ n` for every natural number `n`.
* `Real.one_sub_sq_two_mul_sqrt_div_one_add`: the complementary square of `2√k / (1 + k)`.
* `Real.sq_two_mul_sqrt_div_one_add_lt_one`: this square is less than `1` for `k ≠ 1`.
* `Real.two_mul_sqrt_div_one_add_eq_abs`: the two rational square-root transformations
  compose to the absolute value on `[-1, 1]`.
* `Real.sq_sqrt_one_sub_sq`: `√(1 - t²)² = 1 - t²` for `|t| ≤ 1`.
* `Real.sq_div_one_add_sqrt_one_sub_sq`:
  `(t / (1 + √(1 - t²)))² = (1 - √(1 - t²)) / (1 + √(1 - t²))` for `|t| ≤ 1`.
* `Real.sq_sqrt_one_sub_sq_div`: `√(1 - (b / a)²)² = 1 - (b / a)²` whenever `|b| ≤ |a|`.
* `Real.sq_sqrt_one_sub_sq_lt_one`: `√(1 - t²)² < 1` for nonzero `t`.
* `Real.sqrt_one_sub_sq_pos`: `0 < √(1 - t²)` for `t ∈ (-1, 1)`.
* `Real.sqrt_div_pos`, `Real.pos_of_lt_sqrt_div`: for `0 < b`, `0 < √(a / b)` when `0 < a`, and
  `0 < a` when `x < √(a / b)` for some `x ≥ 0`.
* `Real.exists_pos_sq_mul_eq_of_mul_pos`: `μ ^ 2 * x = c` for some `μ > 0` when `0 < c * x`.
* `Real.sqrt_div_le_one_of_nonpos_of_le`, `Real.sq_mul_le_of_sqrt_div_le`: for `p ≤ 0` and
  `p ≤ q`, `√(q / p) ≤ 1`, and `a ^ 2 * p ≤ q` whenever `√(q / p) ≤ a`.
* `Real.two_mul_add_sq_lt_one`, `Real.two_mul_add_sq_lt_one_of_nonneg`: `2 * t + t ^ 2 < 1` for
  `-√2 - 1 < t < √2 - 1` (and in particular for `0 ≤ t < √2 - 1`).
* `Real.sqrt_mul_le_half_add`: `√(ab) ≤ (a + b) / 2` whenever `0 ≤ a + b`.
* `Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt`: `|√x - √y| (√x + √y) = |x - y|` for `0 ≤ x` and
  `0 ≤ y`.
* `Real.max_sqrt_mul_sq_lt_abs_sq_sub`: for `0 ≤ a`, `0 ≤ t`, and `t < |a - √r|`,
  `max (√r * t) (t ^ 2) < |a ^ 2 - r|`.
* `Real.abs_sqrt_sub_one_le_abs_sub_one`: for every real `μ`, `|√μ - 1| ≤ |μ - 1|`.
* `Real.abs_one_sub_inv_sqrt_le_abs_sub_one`: if `1 ≤ μ + √μ`, `|1 - (√μ)⁻¹| ≤ |μ - 1|`.
* `Real.sqrt_add_le_add_sqrt`: for all reals `a` and `b`, `√(a + b) ≤ √a + √b`.
* `Real.sqrt_le_sqrt_add_sqrt_abs_sub`: for all reals `t` and `s`, `√t ≤ √s + √|t - s|`.
* `Real.abs_sqrt_sub_sqrt_le`: for all reals `t` and `s`, `|√t - √s| ≤ √|t - s|`.
* `Real.holderWith_sqrt`: the square root is `1/2`-Hölder on `ℝ` with constant `1`.
* `Real.lipschitzOnWith_sqrt_Ici`: for `ε > 0`, `√` is `(2 √ε)⁻¹`-Lipschitz on `[ε, ∞)`.
* `Real.one_le_sqrt_one_add_sq`: for every real `t`, `1 ≤ √(1 + t²)`.
* `Real.abs_div_sqrt_sq_add_le_one`: for `p ≥ 0` and every real `t`, `|t / √(t² + p)| ≤ 1`.
* `Real.mul_inv_sqrt_one_add_sq_div_sqrt_one_sub_sq`: `y ↦ y / √(1 - y²)` inverts
  `t ↦ t / √(1 + t²)`.
* `Real.sqrt_one_sub_sq_div_inv_sqrt_one_add_sq`: `y ↦ √(1 - y²) / y` recovers `|t|` from
  `1 / √(1 + t²)`.
* `Real.sqrt_one_add_sq_sub_one_le_abs`: for every real `t`, `√(1 + t²) - 1 ≤ |t|`.
* `Real.sqrt_one_add_sq_sub_one_le_sq_div_two`: for every real `t`, `√(1 + t²) - 1 ≤ t² / 2`.
* `Real.sqrt_sq_add_sq_sub_mem_Icc`: for `t, ε ≥ 0`, `0 ≤ √(t² + ε²) - ε ≤ t`.
* `Real.abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le`: for all reals `a` and `b`,
  `|√(1 + a²) - √(1 + b²)| ≤ |a - b| (|a| + |b|) / 2`.
* `Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub`: for `c ≥ 0`, `t ↦ √(c + t²)` is `1`-Lipschitz.
* `Real.one_add_div_two_le_sqrt_one_add_sq`: for every real `t`, `(1 + t) / 2 ≤ √(1 + t²)`.
* `Real.abs_mul_inv_sqrt_sq_mul_mul`: for `d ≠ 0` and `0 ≤ c`,
  `|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`.
* `Real.inv_sqrt_two_sq_add_inv_sqrt_two_sq`: `((√2)⁻¹)² + ((√2)⁻¹)² = 1`.
* `Real.add_sqrt_sq_add_pos`, `Real.image_add_sqrt_sq_add_eq_Ioi`: for `p > 0`, the substitution
  `t ↦ t + √(t² + p)` is positive and maps `ℝ` onto `(0, ∞)`.
* `Real.strictMono_mul_sqrt_sq_add_sub`: for `c > 0`, `y ↦ y (√(y² + c) − y)` is strictly
  increasing on `ℝ`.
* `Real.setOf_sq_le_eq_Icc`: for `0 ≤ a`, `{x | x² ≤ a} = [-√a, √a]`.
* `Real.abs_le_two_mul_sqrt_iff`: for `0 ≤ q`, `|t| ≤ 2 √q ↔ t² ≤ 4 q`.
* `Real.setOf_le_sq_eq_union`: `{x | a ≤ x²} = (-∞, -√a] ∪ [√a, ∞)`.
* `Real.tendsto_mul_sqrt_nhds_zero`: `c √u → 0` as `u → 0`.
* `Real.tendsto_mul_sqrt_nhdsGT_zero`, `Real.tendsto_sqrt_nhdsGT_zero`: for `c > 0`,
  `c √u → 0⁺` as `u → 0⁺`.
* `Real.tendsto_div_mul_add_sqrt_sq_add_atTop`: for `β ≠ -1`,
  `α / (β y + √(y² + c)) → 0` as `y → +∞`.
* `Real.tendsto_sqrt_mul_sqrt_add_one_sub_sqrt`: `√x (√(x + 1) - √x) → 1/2` as `x → ∞`.
* `Real.sq_sqrt_sub_sqrt`: `(√a - √b)² = a + b - 2√(ab)` for `0 ≤ a` and `0 ≤ b`.
* `Real.sqrt_bounds_of_abs_sub_le`: `√y / r ≤ √x ≤ r √y` when `|x - y| ≤ (1 - r⁻²) y`
  and `1 ≤ r`.
* `Real.sqrt_le_quadratic_add_cubic`, `Real.exists_forall_sqrt_le_quadratic_add_cubic`: explicit
  and uniform quadratic-plus-cubic upper bounds for `√y`.
* `Real.one_le_sqrt_natAbs`: `1 ≤ √d.natAbs` for any nonzero integer `d`.
* `Real.tendsto_sqrt_nhds_zero_iff`: an eventually nonnegative function tends to `0` exactly when
  its square root does.
* `Real.nat_sqrt_floor_le_real_sqrt`, `Real.real_sqrt_lt_nat_sqrt_floor_add_one`,
  `Real.nat_floor_real_sqrt_eq_nat_sqrt_floor`: for every real `x`, the natural square root of
  `⌊x⌋₊` satisfies `Nat.sqrt ⌊x⌋₊ ≤ √x < Nat.sqrt ⌊x⌋₊ + 1`, so `⌊√x⌋₊ = Nat.sqrt ⌊x⌋₊`.
* `Real.floor_sqrt_two`, `Real.fract_sqrt_two`: the integer part `1` and the fractional part
  `√2 - 1` of `√2`.
* `ENNReal.ofReal_sqrt_sq`: `ENNReal.ofReal (√t) ^ 2 = ENNReal.ofReal t` for every real `t`.
* `Real.sqrtUnit`, `Real.sq_sqrtUnit`, `Real.sqrtUnit_sq`: the positive square root of a positive
  real as a unit of `ℝ`, with `(sqrtUnit hQ) ^ 2 = Q` and `sqrtUnit _ = q` for a positive unit `q`.
* `TauCeti.le_sqrt_two_mul_iff_forall_mul_le`: for `0 ≤ D` and `0 ≤ v`, `d ≤ √(2 * v * D)` holds
  iff `t * d ≤ D + v * t ^ 2 / 2` for all `t ≥ 0`.
* `TauCeti.tendsto_sqrt_natCast_add_one_atTop`: `√(n + 1) → ∞` along the natural numbers, the
  divergence of the normalization of an `(n + 1) × (n + 1)` random matrix.

## References

`Real.abs_sqrt_sub_one_le_abs_sub_one` and `Real.abs_one_sub_inv_sqrt_le_abs_sub_one` come from
the [AIQ DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
`ForTauCeti/Analysis/SpecialFunctions/Sqrt.lean`.

`Real.add_sqrt_sq_add_pos` and `Real.image_add_sqrt_sq_add_eq_Ioi` are extracted from, and their
proofs adapted from, Jeremy Tan's
[Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
`376352b6e080265bc0380074baaf9aafa0b70a80`.

`Real.strictMono_mul_sqrt_sq_add_sub` and `Real.tendsto_div_mul_add_sqrt_sq_add_atTop` are
adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

namespace Real

/-- Doubling the argument does not decrease the square root. There is no sign hypothesis: both
sides vanish when `x ≤ 0`. -/
theorem sqrt_le_sqrt_two_mul (x : ℝ) : √x ≤ √(2 * x) := by
  rcases le_total 0 x with h | h
  · exact sqrt_le_sqrt (by linarith)
  · rw [sqrt_eq_zero_of_nonpos h]
    positivity

/-- For every real `t`, `1 ≤ √(1 + t²)`. -/
theorem one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ √(1 + t ^ 2) :=
  one_le_sqrt.mpr (by nlinarith [sq_nonneg t])

section Limits

open Filter
open scoped Topology

end Limits

end Real

namespace ENNReal

end ENNReal

namespace TauCeti

end TauCeti
