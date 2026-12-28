/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Annulus.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact

/-!
# Closed and rescaled annuli

In any metric space, `rescaledClosedAnnulus` selects points whose distance from the center,
divided by a positive scale `L`, lies between the given radii. The metric on
`RescaledClosedAnnulus` also divides the original distance by `L`
(`dist_rescaledClosedAnnulus`). This is the source space in
`TauCeti.Topology.MetricSpace.AsymptoticCone.Annulus`.

The closed annulus `{z | a ≤ dist z c ∧ dist z c ≤ b}` about `c` is compact in a proper space
(`Metric.isCompact_annulus`), and likewise when it is written with the norm. Shrinking the radii
gives a smaller annulus (`TauCeti.setOf_le_norm_sub_le_subset`); in particular
`a ≤ ‖z - c‖ ≤ b` lies in `a / 2 ≤ ‖z - c‖ ≤ 3b / 2` for radii of any sign
(`TauCeti.setOf_le_norm_sub_le_subset_half_three_halves`). An annulus of inner radius `a > 0`
and outer radius `b < R` about `c` lies in the punctured ball of radius `R`
(`TauCeti.setOf_le_norm_sub_le_subset_ball_sdiff_singleton`), and a closed ball about `z` of
radius `ρ` lies in the annulus about `c` with radii `‖z - c‖ ∓ ρ`
(`TauCeti.closedBall_subset_setOf_le_norm_sub_le`).

A map continuous on a closed annulus `a ≤ ‖z - c‖ ≤ b` of a proper real normed space maps it into
a closed set `S` as soon as its inner sphere goes into an open set `O ⊇ S` and, for each outer
radius `ρ ≤ b`, mapping the annulus `a ≤ ‖z - c‖ ≤ ρ` into `O` forces mapping it into `S`
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`). This is an induction on the outer
radius: at the smallest radius of a point mapped outside `O`, every point inside is mapped into
`S`, and so is that point, as a limit along its ray. A variant keeps an annulus inside a chart,
measuring closeness through a map `ψ` continuous on an open set `s`: if the inner sphere goes near
`y₀`, and every annulus mapped into the piece of `s` over `closedBall y₀ r` has image within
`r / 4` of a point `p` mapped near `y₀`, then the whole annulus is mapped into the piece over
`closedBall y₀ (3 r / 8)` (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`).
-/

public section

open Filter Metric Set Topology

namespace Metric

/-- A closed annulus is compact in a proper space. -/
theorem isCompact_annulus {E : Type*} [PseudoMetricSpace E] [ProperSpace E] (c : E) (a b : ℝ) :
    IsCompact {z : E | a ≤ dist z c ∧ dist z c ≤ b} :=
  (isCompact_closedBall c b).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    fun _ hz ↦ hz.2

end Metric

namespace TauCeti

section Rescaled

variable {X : Type*} [MetricSpace X] {p : X}

end Rescaled

/-- A closed annulus written with the norm is compact in a proper seminormed group. -/
theorem isCompact_setOf_le_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (c : E) (a b : ℝ) : IsCompact {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
  simpa only [dist_eq_norm] using Metric.isCompact_annulus c a b

end TauCeti
