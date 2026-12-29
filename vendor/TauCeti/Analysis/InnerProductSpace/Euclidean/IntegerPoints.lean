/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Euclidean/IntegerPoints.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Integer points in Euclidean balls

This file defines the lattice point `TauCeti.latticePoint j` of `EuclideanSpace ℝ ι` with integer
coordinates `j : ι → ℤ`. A closed ball of radius `R ≥ 0` about the origin contains finitely many
lattice points, and at most `(e (1 + √π R / √n))ⁿ` of them, where `n` is the cardinality of `ι`.
For `R` of order at least `√n` this is of order `(C R / √n)ⁿ`, like the volume of the ball, while
the packing bound for `1`-separated points only gives `(1 + 2 R)ⁿ`. Counts of this kind bound the
size of nets made of normalized integer points.

The proof uses an exponential weight. Each lattice point `latticePoint p` of the ball has
`1 ≤ exp (t (R² - ‖latticePoint p‖²))` for `t ≥ 0`. The sum of these weights over the integer
points of a box is `exp (t R²)` times the `n`-th power of a one-dimensional Gaussian sum, which
`Real.sum_exp_neg_mul_int_sq_le` bounds by `1 + √(π / t)`. The choice `t = n / R²` gives the
bound.

Rounding the coordinates of a real vector `x` gives an integer point at squared distance at most
`(1 / 8) * ∑ k, (1 - cos (2π x k))` from `x`, so `x` is close to the integer lattice wherever this
sum is small. In small-ball estimates, a product of moduli of characteristic functions is bounded
by an average, over a symmetrization variable `w`, of the exponential of minus such a sum. For each
fixed `w`, the frequencies at which the sum is small are therefore those whose dilation is close to
the integer lattice. This is how small-ball estimates reach the arithmetic structure of the
coefficients.

## Main definitions

* `TauCeti.latticePoint j`: the point of `EuclideanSpace ℝ ι` with integer coordinates `j`.

## Main results

* `TauCeti.latticePoint_single`: the lattice point of `m eᵢ` is `m eᵢ`.
* `TauCeti.tendsto_inv_smul_latticePoint_floor`: as `R → ∞`, the lower corners `R⁻¹ ⌊R x⌋` of
  the cells of side `R⁻¹` containing `x` tend to `x`.
* `TauCeti.injective_of_norm_latticePoint_eq_two_pow`: integer points whose lattice points have
  the norms `2^j` are distinct.
* `TauCeti.norm_le_norm_latticePoint` and `TauCeti.norm_latticePoint_le`: the supremum norm of
  `j : ι → ℤ` is at most the Euclidean norm of its lattice point, which is at most `card ι` times
  the supremum norm.
* `TauCeti.finite_setOf_norm_latticePoint_le`: a closed ball contains finitely many lattice
  points.
* `TauCeti.card_le_of_forall_norm_latticePoint_le`: the bound `(e (1 + √π R / √n))ⁿ`.
* `EuclideanSpace.eight_mul_norm_sub_latticePoint_round_sq_le_sum_one_sub_cos`: the distance to
  the rounded integer point through `∑ k, (1 - cos (2π x k))`.

## References

* M. Rudelson and R. Vershynin, *Smallest singular value of a random rectangular matrix*,
  Comm. Pure Appl. Math. 62 (2009), proof of Lemma 4.7, where a bound of this order is used.
-/

public section

open Finset Real

namespace TauCeti

/-- The point of `EuclideanSpace ℝ ι` with integer coordinates `j`. -/
noncomputable def latticePoint {ι : Type*} (j : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (j i : ℝ)

@[simp]
theorem latticePoint_apply {ι : Type*} (j : ι → ℤ) (i : ι) : latticePoint j i = j i :=
  (rfl)

theorem latticePoint_sub {ι : Type*} (j j' : ι → ℤ) :
    latticePoint (j - j') = latticePoint j - latticePoint j' := by
  ext i
  simp

variable {ι : Type*} [Fintype ι]

end TauCeti
