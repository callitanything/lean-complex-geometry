/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Exp/Limits.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Limits of the real exponential

Mathlib records `Real.tendsto_exp_nhds_zero_nhds_one : exp u → 1` as `u → 0`. This file adds
the scaled form `c e^{a u} → c`, which is how a discount factor `K e^{-r τ}` approaches the
undiscounted amount `K` as the time `τ` tends to `0`, and the first-order limit
`(e^{a t} - 1) / t → a`, the difference quotient of `t ↦ e^{a t}` at zero, which identifies the
generator of an exponentially rescaled semigroup. At infinity, it records that an exponentially
decaying bound `c e^{-κ s}`, `κ > 0`, tends to zero as `s → ∞`. Consequently a two-term bound
`C (e^{-c v / u} + e^{-c √v})` with `c > 0` is below any `ε > 0` once `v ≥ L u` for a large
enough `L`, uniformly in `u` bounded below. With `u = log q` and `v = log x` this is the
relative error in Linnik's range, small once `x ≥ q ^ L`.

## Main declarations

* `Real.tendsto_mul_exp_mul_nhds_zero`: `c e^{a u} → c` as `u → 0`.
* `Real.tendsto_exp_mul_abs_sub_nhds`: `e^{a |t - s|} → 1` as `t → s`.
* `Real.le_of_forall_pos_le_exp_mul`: a bound `a ≤ e^{δ c} N` for all `δ > 0` gives `a ≤ N`.
* `Real.tendsto_exp_mul_sub_one_div`: `(e^{a t} - 1) / t → a` as `t → 0`, `t ≠ 0`.
* `Real.eventually_mul_lt_and_exp_mul_sub_one_lt`: near `0`, both `a x` and `e^{b x} - 1` are
  smaller than a given `ε > 0`.
* `Real.isBigO_exp_comp_sub_one`: if `f → 0` and `f = O(g)` along a filter, then
  `e^f - 1 = O(g)`.
* `Real.tendsto_const_mul_exp_neg_mul_atTop`: `c e^{-κ s} → 0` as `s → ∞`, for `κ > 0`.
* `Real.tendsto_const_mul_exp_mul_atBot`: `c e^{κ s} → 0` as `s → -∞`, for `κ > 0`.
* `Real.exists_mul_exp_neg_div_add_exp_neg_sqrt_le`: `C (e^{-c v / u} + e^{-c √v}) ≤ ε` once
  `L u ≤ v`, uniformly in `u ≥ δ > 0`.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Real

/-- For all `c` and `a`, `c e^{a u}` tends to `c` as `u → 0`. -/
theorem tendsto_mul_exp_mul_nhds_zero (c a : ℝ) :
    Tendsto (fun u => c * exp (a * u)) (𝓝 0) (𝓝 c) := by
  have h : Continuous fun u => c * exp (a * u) := by fun_prop
  simpa using h.tendsto 0

/-- If `a ≤ e^{δ c} N` for every `δ > 0`, then `a ≤ N`: the limit `δ → 0` that removes a damping
factor such as a Gaussian `e^{δ (z - θ)²}` from a norm bound. -/
theorem le_of_forall_pos_le_exp_mul {a c N : ℝ} (h : ∀ δ > 0, a ≤ exp (δ * c) * N) : a ≤ N :=
  ge_of_tendsto
    ((tendsto_mul_exp_mul_nhds_zero N c).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ hδ =>
      (h δ hδ).trans_eq (by rw [mul_comm N, mul_comm c]))

end Real
