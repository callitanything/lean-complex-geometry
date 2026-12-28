/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Analytic/Binomial.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Ring.Subgroup

/-!
# Convergence of binomial and multichoose power series

This file determines the exact unconditional summability domain of the power series with
generalized multichoose coefficients and positive real parameter.  The result applies to both real
and complex arguments.  These results supply the analytic criterion used to determine the exact
integrability domain of the negative-binomial probability-generating function.

It also treats the binomial series `binomialSeries 𝔸 a`, the power series of `(1 + y) ^ a`, with
values in a normed algebra `𝔸` over `ℝ` or `ℂ` rather than a normed division ring. Its radius is
still at least `1`, since its coefficients are scalars, so it converges on the open unit ball when
`𝔸` is complete. On the open unit ball of a Banach algebra the sums of the series for `a` and `b`
multiply to the sum of the series for `a + b`, by the Chu–Vandermonde identity, and in any normed
algebra the series for a natural number `n` sums to `(1 + y) ^ n`. In particular the binomial series
of `1 / 2` is a square root of `1 + y` for `‖y‖ < 1`, in any Banach algebra over `ℝ`
(`TauCeti.mul_self_sqrtNearOne`).

## Main declarations

* `TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one` — the multichoose binomial
  series on the open unit interval.
* `TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one` — the complex-valued
  multichoose binomial series on the open unit disk, and
  `TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one`, the same with sum `(1 - z) ^ (-r)`.
* `TauCeti.hasSum_integral_mul_multichoose_mul_pow` — termwise integration over `[0, 1]` of the
  binomial series of `(1 - v t) ^ (-a)` against an integrable weight, when `‖v t‖ ≤ q < 1`.
* `TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one` — exact summability of
  `∑ n, multichoose r n * q ^ n` for `0 < r`.
* `TauCeti.norm_multichoose_le_of_norm_le` — norm bound
  `‖Ring.multichoose w n‖ ≤ Ring.multichoose r n` for `‖w‖ ≤ r`.
* `TauCeti.norm_eval_ascPochhammer_div_factorial_le` — norm bound
  `‖(ascPochhammer 𝕂 n).eval w / n !‖ ≤ Ring.multichoose r n` for `‖w‖ ≤ r`.
* `TauCeti.exists_abs_one_add_rpow_sub_sum_le` — the remainder of the real binomial series of
  `(1 + u) ^ r` after `K` terms is `O(|u| ^ K)` as `u → 0`.
* `TauCeti.isBigO_one_add_cpow_sub_sum` — the remainder of the complex binomial series of
  `(1 + z) ^ c` after `K` terms is `O(z ^ K)` as `z → 0`.
* `TauCeti.isBigO_one_add_pow_sub_one_add_mul` — the linear approximation to a natural power
  has quadratic remainder near zero.
* `TauCeti.exists_pos_eventually_cobounded_abs_re_one_sub_one_sub_inv_pow_le` — the
  real part of the reciprocal-power expression decays quadratically in any fixed vertical strip.
* `TauCeti.binomialSeries_radius_ge_one_of_normedRing` — the binomial series has radius at least
  `1` in every normed algebra over `ℝ` or `ℂ`.
* `TauCeti.binomialSeries_sum_mul_binomialSeries_sum` — on the open unit ball of a Banach algebra,
  `(1 + y) ^ a * (1 + y) ^ b = (1 + y) ^ (a + b)` for the sums of the binomial series.
* `TauCeti.binomialSeries_sum_natCast` — for a natural number `n` the binomial series sums to
  `(1 + y) ^ n`.
* `Complex.summable_norm_and_hasSum_rescale_binomialSeries` — the rescaled formal binomial
  series converges absolutely to the principal complex power.
* `Real.hasSum_ringChoose_mul_pow` — `∑ₙ (a choose n) xⁿ = (1 + x) ^ a` for `|x| < 1`.
* `Real.hasSum_ringChoose_two_mul_mul_pow_two_mul` — its even part,
  `∑ₖ (a choose 2k) x²ᵏ = ((1 + x) ^ a + (1 - x) ^ a) / 2` for `|x| < 1`.
* `Complex.hasSum_ringChoose_mul_pow` — `∑ₙ (a choose n) zⁿ = (1 + z) ^ a` on the open unit disk.
* `TauCeti.differentiable_ringChoose` — the generalized binomial coefficient `Ring.choose r k` is
  an entire function of `r`.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section NormedAlgebra

variable {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- The binomial series has radius at least `1` in every normed algebra over `ℝ` or `ℂ`, not only
in a normed division ring (`binomialSeries_radius_ge_one`). It converges on the open unit ball when
the algebra is complete (`TauCeti.hasSum_binomialSeries`). -/
theorem binomialSeries_radius_ge_one_of_normedRing (a : 𝕂) :
    1 ≤ (binomialSeries 𝔸 a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨C, -, hC⟩ := (binomialSeries 𝕂 a).norm_mul_pow_le_of_lt_radius
    (hr.trans_le binomialSeries_radius_ge_one)
  refine (binomialSeries 𝔸 a).le_radius_of_bound (max C ‖binomialSeries 𝔸 a 0‖) fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · refine le_max_of_le_left ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (hC n))
    calc ‖binomialSeries 𝔸 a n‖ ≤ ‖Ring.choose a n‖ :=
          FormalMultilinearSeries.ofScalars_norm_le _ _ _ hn
      _ = ‖binomialSeries 𝕂 a n‖ := (FormalMultilinearSeries.ofScalars_norm 𝕂 _ n).symm

/-- A point of the open unit ball lies in the ball of convergence of every binomial series. -/
theorem mem_eball_binomialSeries_radius {y : 𝔸} (hy : ‖y‖ < 1) (a : 𝕂) :
    y ∈ Metric.eball (0 : 𝔸) (binomialSeries 𝔸 a).radius := by
  refine lt_of_lt_of_le ?_ (binomialSeries_radius_ge_one_of_normedRing a)
  rwa [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- The sum of the binomial series is the sum of its terms `(a choose n) • yⁿ`. -/
theorem binomialSeries_sum_eq_tsum (a : 𝕂) (y : 𝔸) :
    (binomialSeries 𝔸 a).sum y = ∑' n, Ring.choose a n • y ^ n :=
  FormalMultilinearSeries.ofScalars_sum_eq _ y

/-- **The binomial series multiply as powers.** On the open unit ball of a Banach algebra the
sums of the binomial series of `a` and `b`, which are `(1 + y) ^ a` and `(1 + y) ^ b`, multiply to
the sum of the binomial series of `a + b`. This is the Chu–Vandermonde identity
`∑_{i + j = n} (a choose i) (b choose j) = (a + b choose n)` for the Cauchy product. -/
theorem binomialSeries_sum_mul_binomialSeries_sum [CompleteSpace 𝔸] (a b : 𝕂) {y : 𝔸}
    (hy : ‖y‖ < 1) :
    (binomialSeries 𝔸 a).sum y * (binomialSeries 𝔸 b).sum y =
      (binomialSeries 𝔸 (a + b)).sum y := by
  have hnorm (c : 𝕂) : Summable fun n ↦ ‖Ring.choose c n • y ^ n‖ := by
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq] using
      (binomialSeries 𝔸 c).summable_norm_apply (mem_eball_binomialSeries_radius hy c)
  rw [binomialSeries_sum_eq_tsum, binomialSeries_sum_eq_tsum, binomialSeries_sum_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm a) (hnorm b)]
  refine tsum_congr fun n ↦ ?_
  rw [Ring.add_choose_eq n (Commute.all a b), Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij, mul_smul]

/-- For a natural number `n` the binomial series is the binomial expansion of `(1 + y) ^ n`,
a finite sum, at every point of the algebra. -/
theorem binomialSeries_sum_natCast (n : ℕ) (y : 𝔸) :
    (binomialSeries 𝔸 (n : 𝕂)).sum y = (1 + y) ^ n := by
  rw [binomialSeries_sum_eq_tsum, tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ?_,
    add_comm (1 : 𝔸) y, (Commute.one_right y).add_pow]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Ring.choose_natCast, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      Nat.cast_comm]
  · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero,
      zero_smul]

end NormedAlgebra

end TauCeti

namespace Real

end Real

namespace Complex

end Complex

end
