/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Maps/Proper/Metric.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.Order.Sublevel

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Bounded perturbations of proper maps

A continuous map at uniformly bounded distance from a proper map into a proper metric space
is proper. For example, a uniformly small smooth perturbation of a proper real-valued
exhaustion function remains proper. The source needs no metric or separation assumptions.
Conversely, a proper map into a proper metric space has bounded range exactly when its source is
compact (`IsProperMap.isBounded_range_iff_compactSpace`), so on a noncompact space a bounded
function is never an exhaustion.

The proof uses Mathlib's compactness of closed thickenings in proper metric spaces: the
inverse image of a compact set under the perturbed map is a closed subset of the original
map's inverse image of a compact thickening. Likewise, a family whose images under a proper map
into a proper metric space frequently lie in a bounded set has a cluster point
(`IsProperMap.exists_mapClusterPt_of_frequently_mem`).

In a proper seminormed group with continuous right translations, such as any proper seminormed
commutative group, the squared distance `v ↦ ‖v - a‖ ^ 2` from a point tends to infinity along the
cocompact filter, so it is proper (`TauCeti.isProperMap_norm_sq_sub`), and so is its composition
with any proper map, such as a closed embedding (`IsProperMap.comp`). These are the
squared-distance exhaustions of closed subsets of Euclidean space used in Morse theory.
Conversely, along a continuous map into such a group that is moreover normed, the squared
distance is proper only if the map is proper, so along the inclusion of a subset only if the
subset is closed
(`TauCeti.isProperMap_norm_sq_sub_comp_iff`, `TauCeti.isProperMap_norm_sq_sub_subtypeVal_iff`).
For example, in a normed group punctured at a non-isolated point `y`, the bounded sublevel
`{v | ‖v - a‖² ≤ r}` accumulates at the puncture and is not compact when `‖y - a‖² < r`
(`TauCeti.not_isCompact_compl_singleton_inter_preimage_Iic`), so the squared distance is not
proper (`TauCeti.not_isProperMap_norm_sq_sub_compl_singleton`).
-/

public section

open Set
open scoped Topology

namespace TauCeti

/-- A continuous map at uniformly bounded distance from a proper map into a proper metric
space is proper. The bound need not be positive; this includes maps from an empty space. -/
theorem _root_.IsProperMap.of_dist_le {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [ProperSpace Y] {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    {C : ℝ} (hfg : ∀ x, dist (f x) (g x) ≤ C) : IsProperMap g := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hg, fun K hK ↦ ?_⟩
  refine (hf.isCompact_preimage (hK.cthickening (r := C))).of_isClosed_subset
    (hK.isClosed.preimage hg) ?_
  intro x hx
  exact Metric.mem_cthickening_of_dist_le (f x) (g x) C K hx (hfg x)

section Punctured

variable {F : Type*} [NormedAddGroup F] [SeparatelyContinuousAdd F]

end Punctured

end TauCeti
