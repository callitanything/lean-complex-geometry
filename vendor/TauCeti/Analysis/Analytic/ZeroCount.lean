/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Analytic/ZeroCount.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

/-!
# The zero count of an analytic function on a disc

The zero count of `f` on an open disc is the finitely supported sum
`∑ᶠ z ∈ ball c R, analyticOrderNatAt f z`. It is what the argument principle produces — through
`TauCeti.Contour.argumentPrinciple_divisor` and the bridge
`MeromorphicOn.divisor_eq_analyticOrderNatAt` — and what Rouché's theorem
(`TauCeti.rouche_symm`) and Hurwitz's theorem (`TauCeti.hurwitz`) compare. This file collects the
facts about that sum which those consumers need, none of which mentions either theorem.
They are stated for a function `f : 𝕜 → E` into a normed space; the detection criterion and the
results that use nonvanishing on the bounding sphere need the closed disc to be preconnected, so
they are stated over `RCLike 𝕜`.

The same zeros, listed with multiplicity rather than summed, form the multiset
`AnalyticOnNhd.zeroMultiset f s`, the sum over `z ∈ s` of `analyticOrderNatAt f z` copies of `z`.
For `f` analytic on a closed disc and `s` the open disc it is finite, with the zero count as its
cardinality. When `f` has no zero on the bounding sphere, the multiplicity of each point of the
closed disc is its order of vanishing. Symmetric functions of this multiset are what the weighted
argument principle (`TauCeti.Contour.sum_map_zeroMultiset_eq_circleIntegral`) computes.

Care is needed about points of *infinite* order, where `f` vanishes identically nearby:
`analyticOrderNatAt` reads `0` there, exactly as it does where `f` does not vanish at all, so the
count does not see such a point. That is why detecting a zero from a vanishing count
(`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`) needs a hypothesis ruling infinite
order out. One point of the closed disc at which `f` is nonzero is enough: the disc is convex, hence
preconnected, so `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` propagates the finite
order there to every point. A count of `1`, by contrast, already witnesses a point of finite
order, so `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_one_iff` needs no extra nonvanishing
hypothesis.

## Main results

* `MeromorphicOn.analyticOrderNatAt_le_finsum_ball` — the order of vanishing at a single point of
  the open disc is at most the total count.
* `MeromorphicOn.finite_ball_inter_support_analyticOrderNatAt` — only finitely many points of the
  open disc have nonzero order.
* `TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero` — a function without zeros on
  a set has count `0` there.
* `AnalyticOnNhd.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum` — a function analytic on a
  closed disc and nonzero somewhere on it has finitely many zeros in the open disc, which carry
  the whole count.
* `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff` — conversely, given a point of the
  closed disc where `f` does not vanish, a count of `0` means there is no zero in the open disc at
  all.
* `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_one_iff`,
  `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_one_iff_deriv_ne_zero` — a count of `1` means
  there is a unique zero in the open disc, and `f` has a simple zero (`deriv f z ≠ 0`) there.
* `AnalyticOnNhd.zeroMultiset` — the zeros in a set, counted with multiplicity. On the open disc,
  `AnalyticOnNhd.count_zeroMultiset`, `AnalyticOnNhd.mem_zeroMultiset` and
  `AnalyticOnNhd.card_zeroMultiset` compute its multiplicities, members and cardinality.
* `AnalyticOnNhd.mem_zeroMultiset_iff`, `AnalyticOnNhd.analyticOrderAt_eq_count_zeroMultiset` —
  with no zero on the sphere, its members are the zeros in the open disc and its multiplicities are
  the orders of vanishing.
* `AnalyticOnNhd.zeroMultiset_eq_replicate` — a single zero of order `d` in the open disc gives `d`
  copies of that zero.

## References

* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.
-/

public section

open Metric

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-! ### The multiset of zeros -/

namespace AnalyticOnNhd

variable {g : 𝕜 → E}

variable [ProperSpace 𝕜]

end AnalyticOnNhd

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-- If `g` is analytic on a closed disc and does not vanish at some point of it, then it has
finitely many zeros in the open disc, and the sum over the open disc of the orders of vanishing of
`g` is the sum of those orders over the finite set `S` of zeros. -/
theorem AnalyticOnNhd.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum {g : 𝕜 → E}
    {c a : 𝕜} {r : ℝ}
    (hg : AnalyticOnNhd 𝕜 g (closedBall c r)) (ha : a ∈ closedBall c r) (hga : g a ≠ 0) :
    ∃ S : Finset 𝕜, (∀ z, z ∈ S ↔ z ∈ ball c r ∧ g z = 0) ∧
      (∑ᶠ z ∈ ball c r, analyticOrderNatAt g z) = ∑ z ∈ S, analyticOrderNatAt g z := by
  classical
  have hfin : {z | z ∈ ball c r ∧ g z = 0}.Finite :=
    (hg.finite_setOf_mem_and_eq_zero_of_isCompact (convex_closedBall _ _).isPreconnected
      ha hga (isCompact_closedBall _ _) subset_rfl).subset
      fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
  refine ⟨hfin.toFinset, fun z => by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq],
    finsum_mem_eq_sum_of_subset _ (fun z hz => ?_) fun z hz => ?_⟩
  · exact (hfin.mem_toFinset (a := z)).2
      ⟨hz.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.1 hz.2)⟩
  · exact (Finset.mem_coe.1 hz |> hfin.mem_toFinset.1).1

/-! ### The zeros in a disc with no zero on the boundary -/

namespace AnalyticOnNhd

variable {g : 𝕜 → E}

end AnalyticOnNhd

end RCLike
