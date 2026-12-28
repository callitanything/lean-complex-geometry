/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Finset/Fiber/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Chebyshev

/-!
# Regrouping a finite sum by the fibres of a map

A sum (or product) over a finite type can be taken fibrewise along any map out of it: sum over
the values the map actually takes, and within each value over the indices sent there.

Mathlib's `Fintype.sum_fiberwise` says this with the outer sum ranging over the whole codomain,
which needs the codomain finite. The version here indexes the outer sum by the *image* instead,
so it applies to a map into an arbitrary type — the situation whenever the codomain is a
quotient or a subtype with no finiteness available.

Regrouping along the coordinate projections of a finite dependent product turns a sum whose
summand is weighted by a sum of coordinate functions into a sum of one-coordinate sums against
the fibrewise masses; this is the algebraic core of multi-marginal linear programming.

Fibres over values the map does not take are empty, so a property holding at `0` (or `1`) and
for the fibre sums over the range holds for the fibre sum over every value of the codomain.

## Main results

* `TauCeti.prod_eq_prod_image_fiber`, `TauCeti.sum_eq_sum_image_fiber`: `∏ i, F i` is the
  product, over the values `g` takes, of the products of `F` over the fibres of `g`.
* `Equiv.prod_fiber_eq`, `Equiv.sum_fiber_eq`: taking a product or sum over a fibre of an
  equivalence selects its unique term.
* `TauCeti.prod_pow_card_filter_eq_prod_comp`, `TauCeti.sum_card_filter_nsmul_eq_sum_comp`: for
  `g` mapping `s` into `t`, `∏ i ∈ s, f (g i)` is the product over `j ∈ t` of `f j` raised to the
  size of the fibre of `g` over `j`.
* `TauCeti.sum_smul_eq_sum_smul_sum_filter`: a linear combination `∑ i ∈ s, c i • v i` is the
  sum, over the coefficients `a` in any `t` containing them, of `a` times the sum of the `v i` with
  coefficient `a`.
* `TauCeti.sum_sum_eval_mul`: summing `(∑ i, φ i (z i)) * f z` over a finite dependent product
  regroups, coordinate by coordinate, into `∑ i, ∑ a, φ i a * ∑ z with z i = a, f z`.
* `TauCeti.sum_sum_mul_apply_eq_sum_sum_sum_ite_mul`: a double sum of
  `w x y * f (T x y) (S x y)` is the double sum over `(t, s)` of the weight of the fibre of
  `(T, S)` over `(t, s)` times `f t s`.
* `TauCeti.prod_filter_eq_apply_of_injective`, `TauCeti.sum_filter_eq_apply_of_injective`: along
  an injective map the fibre product (sum) at the value of `j` is just `F j`.
* `TauCeti.lt_sum_filter_eq_apply_of_injective`: a strict lower bound for `F` bounds every fibre
  sum of an injective map.
* `TauCeti.forall_prod_filter_eq_of_forall_apply`,
  `TauCeti.forall_sum_filter_eq_of_forall_apply`: a property holding at the unit and at fibre
  products over the range holds at every fibre product; for instance a lower bound `c ≤ 0` on
  the fibre sums over the range bounds every fibre sum.
* `Finset.card_filter_apply_eq_sum_card_filter`: counting elements `e ∈ s` satisfying `P (f e) e`
  splits fiberwise along `f` over any `t` containing the relevant image values.
* `Finset.sum_sum_ite_eq_sum_card_filter_sq`: the ordered pairs of elements of `s` with the same
  image under `f` number `∑_a m_a²`, where `m_a` is the number of elements of `s` that `f` sends
  to `a` and `a` ranges over any finite set that contains the image of `s`.
* `Finset.card_sq_le_card_mul_card_filter_eq`: Cauchy–Schwarz over the fibres; if `f` maps `s`
  into `t`, then `#s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2}`.
* `TauCeti.sum_mul_eq_zero_iff_const_on_fibers`: a function `g : σ → R` is orthogonal to every
  vector with vanishing fibre sums along `b` if and only if `g` is constant on each fibre of `b`.
-/

public section

namespace TauCeti

open Finset

/-- **A product of values along a map, counted by fibres.** If `g` maps `s` into `t`, then
`∏ i ∈ s, f (g i)` is the product over `j ∈ t` of `f j` raised to the number of `i ∈ s` that `g`
sends to `j`. Unlike `Finset.prod_comp`, the outer index is any `t` containing the image. -/
@[to_additive sum_card_filter_nsmul_eq_sum_comp /-- **A sum of values along a map, counted by
fibres.** If `g` maps `s` into `t`, then `∑ i ∈ s, f (g i)` is the sum over `j ∈ t` of `f j` taken
as many times as there are `i ∈ s` that `g` sends to `j`. Unlike `Finset.sum_comp`, the outer index
is any `t` containing the image. -/]
theorem prod_pow_card_filter_eq_prod_comp {ι κ M : Type*} [DecidableEq κ] [CommMonoid M]
    {s : Finset ι} {t : Finset κ} {g : ι → κ} (h : ∀ i ∈ s, g i ∈ t) (f : κ → M) :
    ∏ j ∈ t, f j ^ #{i ∈ s | g i = j} = ∏ i ∈ s, f (g i) := by
  simp_rw [← prod_const]
  exact prod_fiberwise_of_maps_to' h f

end TauCeti
