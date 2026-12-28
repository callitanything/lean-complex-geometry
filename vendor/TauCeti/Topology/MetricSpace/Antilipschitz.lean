/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Antilipschitz.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Inverse-Lipschitz restrictions and global lower distance bounds

For a continuous injection on a compact set, a uniform lower distance bound for nearby pairs
extends to all pairs. Away from the diagonal, compactness and injectivity supply the missing
positive lower bound. This lets local differential estimates give quantitative embeddings.

We also show that a map `x ↦ (f x, g x)` is antilipschitz, and uniformly inducing when `f` and
`g` are uniformly continuous, on a set where `dist x y` is bounded by a combination of
`dist (f x) (f y)` and `dist (g x) (g y)`.

`AntilipschitzWith.domRestrict_mono` restricts inverse-Lipschitz control on a set to any subset,
and `AntilipschitzWith.dist_le_add_one_mul_of_domRestrict` gives the strictly-positive-constant
distance bound `dist x y ≤ (L + 1) * dist (f x) (f y)` on `s`.

## Inverse-Lipschitz bounds at a point

The same local-to-global principle holds with one point held fixed. A map `f` is antilipschitz
from `x` with constant `K` (`TauCeti.AntilipschitzWithFrom`) when
`edist x y ≤ K * edist (f x) (f y)` for every `y` of the source: the ratio
`dist (f x) (f y) / dist x y` is at least `K⁻¹` for all `y ≠ x`
(`TauCeti.antilipschitzWithFrom_iff_inv_le_div`), the whole source included, and not only near
`x`. Such a bound makes `x` the only point with image `f x`
(`TauCeti.AntilipschitzWithFrom.eq_of_apply_eq`). In the transversality theory of
pseudoholomorphic curves this is the global self-point floor at an anchor point: it separates a
simple curve, whose anchor has no other preimage, from a multiple cover such as `z ↦ z²`, which is
an injective immersion near every anchor `z ≠ 0` but identifies `z` with `-z`.

* If the target is a metric space and `f` is continuous on a compact set `s`, a bound for the
  points `y ∈ s` near `x` extends to all `y ∈ s` as soon as `x` is the only point of `s` with
  image `f x`
  (`IsCompact.exists_forall_dist_le_mul_dist_of_eventually`,
  `Continuous.exists_antilipschitzWithFrom_of_eventually`): away from `x` compactness and the
  injectivity at `x` bound `dist (f x) (f y)` below, while `dist x y` stays bounded.
* The bound with a fixed constant passes to limits of maps and anchor points
  (`TauCeti.AntilipschitzWithFrom.of_tendsto`), so it defines a closed set of pairs of a map and an
  anchor (`TauCeti.isClosed_setOfPred_antilipschitzWithFrom`), and a limit anchor is still the only
  point of its fibre. A lower bound on the extended distance from the image of the anchor to a fixed
  set is also closed, so it can be added to the pieces
  (`TauCeti.isClosed_setOfPred_antilipschitzWithFrom_and_le_infEDist`). With the Arzelà–Ascoli
  theorem this gives compact sets of Lipschitz maps with such an anchor
  (`TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom` and
  `TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom_le_infEDist`, in
  `TauCeti.Topology.ContinuousMap.Ascoli`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, §2.5 (simple curves and injective
  points) and §3.2 (transversality over simple curves).
-/

public section

open Filter Set Metric
open scoped NNReal ENNReal Topology

namespace IsCompact

end IsCompact

namespace AntilipschitzWith

/-- If distances in `X` are controlled by the distances of the images under `f` and `g`, then
`x ↦ (f x, g x)` is antilipschitz, with constant `A + B`. -/
theorem prodMk_of_dist_le {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : X → Y} {g : X → Z} {A B : ℝ≥0}
    (h : ∀ x y, dist x y ≤ A * dist (f x) (f y) + B * dist (g x) (g y)) :
    AntilipschitzWith (A + B) fun x => (f x, g x) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  have hf : dist (f x) (f y) ≤ dist (f x, g x) (f y, g y) := le_max_left _ _
  have hg : dist (g x) (g y) ≤ dist (f x, g x) (f y, g y) := le_max_right _ _
  rw [NNReal.coe_add]
  nlinarith [h x y, mul_le_mul_of_nonneg_left hf A.coe_nonneg,
    mul_le_mul_of_nonneg_left hg B.coe_nonneg]

end AntilipschitzWith

namespace IsCompact

end IsCompact

namespace TauCeti

variable {α β γ : Type*}

section PseudoEMetricSpace

variable [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {K L : ℝ≥0}
  {f : α → β} {x : α}

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace α] [PseudoMetricSpace β] {K : ℝ≥0} {f : α → β} {x : α}

end PseudoMetricSpace

end TauCeti
