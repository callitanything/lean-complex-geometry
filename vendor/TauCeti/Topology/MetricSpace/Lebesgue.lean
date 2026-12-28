/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Lebesgue.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Lebesgue number lemma for neighbourhood covers

Mathlib's `lebesgue_number_lemma_of_metric` is stated for a cover of a compact set by open sets.
This file records the variant for a family of sets such that every point of the compact set has
some member of the family as a neighbourhood, as happens for the preimages of such a cover under
a continuous map. It also records the consequence for an injective continuous map `f` from a
compact space to a metric space: points with close images lie in a common member of any open
cover of the domain, and so a map continuous near a closed set is uniformly continuous on it with
respect to the distances of the images. Finally, a neighbourhood of a compact set and the
Heine–Cantor modulus of a map continuous at its points have a common positive radius.

## Main declarations

* `TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds`: a Lebesgue number for a family of sets
  one of which is a neighbourhood of each point of a compact set.
* `TauCeti.exists_pos_forall_exists_forall_dist_lt_mem`: for an injective continuous map `f` from a
  compact space to a metric space and an open cover of the domain, a positive `m` such that the
  points whose images are at distance less than `m` from any given image `f z` lie in a common
  member of the cover.
* `TauCeti.exists_pos_forall_dist_lt_exists_mem`: the same for two points at a time.
* `TauCeti.exists_pos_forall_dist_lt_mem_of_subset`: for such a map, a closed set `S` and an open
  set `O ⊇ S`, a positive `m` such that the points whose images are at distance less than `m` from
  the image of a point of `S` lie in `O`.
* `TauCeti.exists_pos_forall_dist_lt_dist_lt_of_subset`: for such a map, a closed set `S`, an
  open set `O ⊇ S` and a map `g` continuous on `O`, a positive `m` such that two points of `S`
  whose images are at distance less than `m` have images under `g` less than `ε` apart.
* `IsCompact.exists_pos_forall_mem_and_dist_lt`: for a compact set `L`, a neighbourhood `U` of
  `L`, a map `h` continuous at the points of `L` and `ε > 0`, a positive `η` such that the points
  within `η` of a point `y ∈ L` lie in `U` and are mapped within `ε` of `h y`.
-/

public section

open Function Set Metric Topology

namespace TauCeti

/-- A Lebesgue number for a family of sets `c` such that every point of the compact set `s` has
some `c i` as a neighbourhood: there is `δ > 0` such that the ball of radius `δ` around any point
of `s` is contained in some `c i`. -/
theorem lebesgue_number_lemma_of_metric_of_mem_nhds {α : Type*} {ι : Sort*} [PseudoMetricSpace α]
    {s : Set α} {c : ι → Set α} (hs : IsCompact s) (hc : ∀ x ∈ s, ∃ i, c i ∈ 𝓝 x) :
    ∃ δ > 0, ∀ x ∈ s, ∃ i, ball x δ ⊆ c i := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hs (c := fun i ↦ interior (c i))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 <| (hc x hx).imp fun _ ↦ mem_interior_iff_mem_nhds.2
  exact ⟨δ, hδ, fun x hx ↦ (h x hx).imp fun _ hi ↦ hi.trans interior_subset⟩

end TauCeti
