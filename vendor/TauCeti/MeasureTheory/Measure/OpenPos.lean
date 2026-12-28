/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/OpenPos.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Consequences of positivity on open sets

Mathlib's `Metric.measure_ball_pos` says that a measure positive on nonempty open sets gives
positive measure to every ball of positive radius. In a proper space, where balls are bounded and
so have finite measure under a measure finite on compact sets, the same holds for the real-valued
measure `μ.real`, and likewise for closed balls; so a set `S` with density at least `c` in a ball,
`c μ(ball x R) ≤ μ(ball x R ∩ S)`, has `c ≤ 1`. For a locally finite measure, closed balls of
small positive radius around a point have positive finite measure, so proportions of sets in
shrinking balls are well behaved. Since a property holding almost everywhere holds on a dense
set, an almost everywhere inequality between continuous functions holds everywhere. On a linear
order without extremal elements, the same density shows that such a property holds frequently at
`±∞`.

An almost-everywhere inclusion of an open set in another set implies inclusion in its closure.
In particular, two almost-everywhere equal open sets have the same closure. Taking interiors
then shows that regular open sets are determined by their almost-everywhere classes. Likewise a
continuous function on the closure of an open set is determined by its values almost everywhere on
the set, and two functions continuous on `closure U ∩ V`, for open `U` and `V`, which agree almost
everywhere on `U ∩ V` agree on `closure U ∩ V`.

On a discrete space, such a measure charges every point, so the only null set is empty and
almost everywhere means everywhere. If such a measure gives every point measure zero, on the other
hand, it charges every punctured neighbourhood of a point, so a function tending to `∞` at a point
agrees almost everywhere near it with no function continuous there. The same holds within an open
set whose closure contains the point, for any measure positive on nonempty open sets.

## Main results

* `IsOpen.subset_closure_of_ae_le`: an open set lies in the closure of any set containing it a.e.
* `IsOpen.closure_eq_of_ae_eq`: a.e. equal open sets have equal closures.
* `TauCeti.Icc_subset_closure_of_ae_restrict_Ioo`: a set containing almost every point of `(a, b)`
  is dense in `[a, b]`.
* `IsOpen.neBot_nhdsWithin_inf_ae`: the essential limit filter `𝓝[s] x ⊓ ae μ` at a point of the
  closure of an open set `s` is nontrivial.
* `IsOpen.ext_closure_of_ae_eq`: a continuous function on the closure of an open set is determined
  by its values at almost every point of the set.
* `IsOpen.eqOn_closure_inter_of_ae_eq`: two functions continuous on `closure U ∩ V` that agree
  almost everywhere on `U ∩ V` agree on `closure U ∩ V`.
* `IsOpen.eqOn_diag_of_forall_ae_eq`: local continuous representatives of one function on balls
  around the points of `closure U` glue along the diagonal.
* `TauCeti.eq_of_ae_eq_of_interior_closure_eq`: a.e. equal regular open sets are equal.
* `Metric.measureReal_ball_pos`: a ball of positive radius has positive real measure.
* `Metric.measureReal_closedBall_pos`: a closed ball of positive radius has positive real
  measure.
* `Metric.eventually_measure_closedBall_ne_zero_ne_top`: closed balls of small positive radius
  have positive finite measure.
* `MeasureTheory.Measure.restrict_closedBall_ne_zero_of_mul_le`: a closed ball of positive radius
  in which a set has positive density charges the restriction of the measure to that set.
* `MeasureTheory.Measure.pos_of_lt_mul_measure_ball`: a quantity below `ε μ(ball x R)` forces
  `R > 0`, since the ball is empty otherwise.
* `MeasureTheory.Measure.le_one_of_mul_measure_ball_le`: in a proper space, a lower density
  bound `c μ(ball x R) ≤ μ(ball x R ∩ S)` at a positive radius forces `c ≤ 1`.
* `Continuous.ae_le_iff_le`: continuous functions satisfy `f ≤ᵐ[μ] g` if and only if `f ≤ g`.
* `ContinuousOn.le_of_ae_restrict_Ioo`: an almost everywhere upper bound on `(a, b)` for a function
  continuous on `[a, b]` holds on `[a, b]`.
* `ContinuousOn.le_of_ae_le`: an almost everywhere inequality on an open set `U` between functions
  continuous on `U` holds at every point of `U`.
* `MeasureTheory.ae_eq_top_of_discreteTopology`: on a discrete space, for a measure positive on
  open sets, almost everywhere means everywhere.
* `MeasureTheory.frequently_atTop_of_ae`, `MeasureTheory.frequently_atBot_of_ae`: on a linear
  order without a maximum (minimum), a property of almost every point holds frequently at `+∞`
  (`-∞`).
* `TauCeti.not_continuousAt_of_tendsto_of_ae_eq`,
  `TauCeti.not_continuousWithinAt_of_tendsto_of_ae_eq`: a function tending at a point to a filter
  disjoint from the neighbourhoods of a value, such as `atTop`, has no almost everywhere
  representative continuous there.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsOpen

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {s t : Set X}

end IsOpen

namespace TauCeti

/-- In a proper space, a measure that is positive on nonempty open sets and finite on compact sets
gives every ball of positive radius positive real measure. -/
theorem _root_.Metric.measureReal_ball_pos {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

end TauCeti

end
