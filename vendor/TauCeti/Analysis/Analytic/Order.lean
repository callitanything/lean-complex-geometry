/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Analytic/Order.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The analytic order of products, power maps and derivatives

Extensions of Mathlib's analytic-order calculus: `analyticOrderNatAt` respects eventual equality,
the order is additive over finite products, a product of linear factors with distinct roots has
order `1` at each root, composing with `q ↦ q ^ N` at `0` multiplies the order by `N`, the power
map `w ↦ w ^ m` recentred at `0` has order `m` there for `m ≠ 0`, the recentred function
`f · - f x` has order `1` at `x` exactly when `deriv f x ≠ 0`, and the order is
monotone under domination (`=O`), hence invariant under equivalence up to constant factors (`=Θ`)
and characterized by comparison with the powers `(z - z₀) ^ n`, and at a zero the divided
difference `dslope f a` has order one less than `f`. The order is finite at a point with a
punctured neighbourhood free of zeros, in particular wherever the zeros nearby are confined to a
finite set, and, over a connected, locally connected field, at every point of an open set on
which the function is analytic with compact zero set. If `σ` is analytic at `z` of finite
order `n` and `Φ` is a scalar factor continuous and nonzero at `z`, then `Φ • σ` factors near `z`
as `(w - z) ^ n • v w` with `v` continuous and nonzero at `z`, and `n` is the only exponent of
such a factorization off `z`, even among integer exponents
(`ContinuousAt.eq_of_eventually_sub_zpow_smul_eq`). The finiteness of the zero set itself on a
compact is `AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`, provided by
`TauCeti.Analysis.Analytic.IsolatedZeros`, which mentions no order.

Composing with an analytic map or applying an analytic family of continuous linear maps
cannot decrease the analytic order.

## Main declarations

* `TauCeti.exists_analyticOrderAt_monomial_sub_eq_min`: outside at most two scalar
  coefficients, subtraction of a scalar monomial has the minimum of the two orders.
* `TauCeti.analyticOrderNatAt_congr`: eventual equality preserves the natural analytic order.
* `AnalyticAt.analyticOrderAt_le_comp`: analytic reparametrization cannot decrease the order.
* `AnalyticAt.analyticOrderAt_le_clm_apply`: an analytic family of continuous linear maps
  cannot decrease the order of a vector-valued germ.
* `TauCeti.analyticOrderAt_prod`: the order of `∏ i ∈ s, F i` is `∑ i ∈ s`, of the orders.
* `TauCeti.analyticOrderAt_prod_sub_pow`: the polynomial `∏ a ∈ s, (z - a) ^ m a` has order `m z`
  at each `z ∈ s` and order `0` elsewhere.
* `TauCeti.analyticOrderAt_prod_sub_of_injOn`: a product of linear factors `∏ i ∈ s, (z - r i)`
  with distinct roots has order `1` at each root.
* `TauCeti.analyticOrderAt_comp_pow_zero`: the order of `q ↦ f (q ^ N)` at `0` is `N` times
  the order of `f` at `0`.
* `TauCeti.analyticOrderAt_pow_sub_zero_pow`: the order of `w ↦ w ^ m - 0 ^ m` at `0` is `m`
  for `m ≠ 0`.
* `AnalyticAt.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero`: `f · - f x` has order `1` at `x`
  exactly when `deriv f x ≠ 0`, the `iff` form of Mathlib's
  `AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`.
* `AnalyticAt.analyticOrderAt_le_of_isBigO` and `AnalyticAt.analyticOrderAt_eq_of_isTheta`: an
  analytic function dominated by `f` vanishes to at least the order of `f`, so analytic functions
  equivalent up to constant factors have the same order.
* `AnalyticAt.natCast_le_analyticOrderAt_of_eventually_eq_pow_smul`: a factorization
  `(z - z₀) ^ n • u z` with `u` continuous at `z₀` forces order at least `n`.
* `AnalyticAt.natCast_le_analyticOrderAt_iff_isBigO`,
  `AnalyticAt.analyticOrderAt_eq_natCast_iff_isTheta`, and
  `AnalyticAt.analyticOrderAt_eq_top_iff_forall_isBigO`: an analytic function has order at least `n`
  exactly when it is `O((z - z₀) ^ n)`, order `n` exactly when it is comparable to `(z - z₀) ^ n`,
  and infinite order exactly when it is `O((z - z₀) ^ n)` for every `n`.
* `TauCeti.isLittleO_sub_pow_sub_one_of_le_analyticOrderAt`: a function of analytic order at least
  `T ≥ 1` at `z₀` satisfies `g w - g z₀ = o(‖w - z₀‖ ^ (T - 1))`.
* `TauCeti.isTheta_pow_sub_pow_sub_iff`: powers of `z - z₀` of different exponents are not
  comparable near `z₀`.
* `AnalyticAt.analyticOrderAt_fun_smul_of_ne_zero` and
  `AnalyticAt.analyticOrderAt_fun_mul_of_ne_zero`: scaling or multiplying by an analytic unit
  preserves extended analytic order.
* `AnalyticAt.analyticOrderAt_dslope_add_one`: at a zero `a` of `f`, the divided difference
  `dslope f a` has order one less than `f` at `a`.
* `TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero`: a function with no zero in a punctured
  ball has finite order at its centre.
* `TauCeti.analyticOrderAt_ne_top_of_zeros_subset`: if the zeros in an open set `U` lie in a
  finite set, the order is finite at every point of `U`.
* `AnalyticOnNhd.analyticOrderAt_ne_top_of_isCompact`,
  `AnalyticOnNhd.one_le_analyticOrderNatAt_of_isCompact`: over a connected, locally connected
  field, an analytic function on an open set with compact zero set has finite order at every
  point, and positive finite order at each of its zeros.
* `ContinuousAt.exists_eventually_smul_eq_sub_pow_smul`,
  `ContinuousAt.eq_of_eventually_smul_eq_sub_zpow_smul`: for `Φ` continuous and nonzero at `z` and
  `σ` analytic at `z` of finite order `n`, `Φ • σ` factors with exponent `n` and a factor
  continuous and nonzero at `z`, and every such factorization off `z` has exponent `n`.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft from which this file ports the eventual-equality,
  product, power-map and derivative lemmas onto the current Mathlib pin.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {z₀ : 𝕜}

section LinearMaps

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end LinearMaps

/-- A function analytic at `x` has a simple zero of `f · - f x` at `x` exactly when its
derivative at `x` does not vanish: the `iff` form of Mathlib's
`AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`. -/
theorem _root_.AnalyticAt.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) :
    analyticOrderAt (f · - f x) x = 1 ↔ deriv f x ≠ 0 := by
  refine ⟨fun h => ?_, hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero⟩
  obtain ⟨g, hg, hgx, hfg⟩ := (AnalyticAt.analyticOrderAt_eq_natCast (hf.sub analyticAt_const)).1
    (h.trans Nat.cast_one.symm)
  have hd : HasDerivAt f (g x) x := by
    have h1 := (HasDerivAt.fun_smul ((hasDerivAt_id x).sub_const x)
      hg.differentiableAt.hasDerivAt).add_const (f x)
    simp only [id_eq, sub_self, zero_smul, zero_add, one_smul] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hfg] with z hz
    simp only [pow_one, Pi.sub_apply] at hz
    simp [← hz]
  rwa [hd.deriv]

/-- **A function with no zero off the centre does not vanish identically there.** If `f` is
nonzero at every point of an open ball of positive radius other than its centre `z₀`, then `f`
has finite analytic order at `z₀`.

Nothing is assumed about `f z₀`, which may or may not be zero, nor about analyticity of `f`. -/
theorem analyticOrderAt_ne_top_of_forall_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hzf : ∀ z ∈ Metric.ball z₀ ρ, z ≠ z₀ → f z ≠ 0) : analyticOrderAt f z₀ ≠ ⊤ := fun h ↦
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    eventually_nhdsWithin_iff.mpr <| mem_of_superset (Metric.ball_mem_nhds z₀ hρ) fun z hz ↦
      hzf z hz
  (hne.and (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h))).exists.elim fun _ h ↦ h.1 h.2

end TauCeti

end
