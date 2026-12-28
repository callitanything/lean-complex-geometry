/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Closure.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.DiscreteSubset
import TauCeti.Data.Set.Lattice

/-!
# Closures and neighbourhoods

The Seifert--van Kampen theorem takes as input two sets whose interiors cover the space. A common
choice is the complement of a set `s` together with a set `t` surrounding it. Their interiors
cover the space exactly when `closure s ⊆ interior t`. For a closed point `p`, any neighbourhood of
`p` qualifies. Likewise, an open set `U` and the complement of a closed set `K ⊆ U` have interiors
covering the space; this is the cover used by excision onto a neighbourhood.

A point `y₀` adherent to a set `B` but not in it is approached by `B` in every neighbourhood, so no
neighbourhood of `y₀` lies in a set disjoint from `B` together with `y₀` itself. In particular, a
point adherent to two disjoint sets but in neither has no neighbourhood that misses one of them
away from the point.

A set containing a punctured neighbourhood of a non-isolated point `x` has `x` in its closure.

Let a finite family of sets cover an open set `U`, each set of the family lying inside or outside
`s`, such that a member meeting the closure of another lies in that closure. Then every point of
`closure s ∩ U` lies in a member contained in the closure of a member contained in `s`. This is how
the closure of a set is described through a stratification adapted to it. In such a family with
open union, the members having a given point `x` in their closure still have open union, namely
the union of all members minus the closures of the others; so a stratification near `x` can be
shrunk to the strata adherent to `x`.

Membership in a closed set passes to limits, so pointwise limits of maps into a closed set map
into it.

In a T1 space, when the closure of a set `P` adds only finitely many points, near any point the
closure adds only that point. In particular, when `P = R '' S` records the points of a set `S`,
read back by a map `π`, and the added points are not read back into `S`, the points of the closure
read back into `S` are records, form an open set, and surround every point of the closure.

## Main declarations

* `TauCeti.interior_compl_union_interior_eq_univ_iff`: the interiors of `sᶜ` and `t` cover the
  space if and only if `closure s ⊆ interior t`.
* `TauCeti.interior_compl_singleton_union_interior_eq_univ`: the interiors of the complement of a
  closed point and of a neighbourhood of that point cover the space.
* `TauCeti.interior_union_interior_compl_eq_univ`: the interiors of an open set `U` and of the
  complement of a closed set `K ⊆ U` cover the space.
* `TauCeti.not_subset_union_singleton_of_mem_closure`: an open neighbourhood of a point of
  `closure B \ B` is not contained in `A ∪ {y₀}` for any `A` disjoint from `B`.
* `TauCeti.exists_mem_subset_closure_of_mem_closure_inter`: in a finite cover of an open set `U`
  by sets inside or outside `s` satisfying the frontier condition, a point of `closure s ∩ U` lies
  in a member contained in the closure of a member contained in `s`.
* `TauCeti.isOpen_sUnion_sep_mem_closure`: in a finite family with open union satisfying the
  frontier condition, the members having a given point in their closure have open union.
* `TauCeti.mem_closure_of_mem_nhdsNE`: a set containing a punctured neighbourhood of a
  non-isolated point has that point in its closure.
* `TauCeti.mapsTo_of_tendsto_of_isClosed`: pointwise limits of maps into a closed set map into
  it.
* `TauCeti.subset_closure_range_domRestrict_preimage`: the values of a family that lie in an open
  set contained in the closure of its range are dense in that set.
* `TauCeti.mem_closure_iff_mem_closure_image_of_isInducing_domRestrict`: closure membership along
  a continuous map `f` that is inducing on a subset `s` containing the set, assuming `f '' s` is
  closed and `s` is saturated under `f` (`f ⁻¹' (f '' s) ⊆ s`).
* `TauCeti.closure_eq_of_isInducing_domRestrict`: transferring a closure computation along an
  injective continuous map `f` that is inducing on a subset `s` containing the set, assuming
  `f '' s` is closed.
* `TauCeti.subset_closure_range_subtypeVal_inter`: the points of `L` lying in an open set
  contained in the closure of `L` are dense in that set.
* `TauCeti.subset_closure_range_subtypeVal_inter_of_subset`: if the points of `L` lying in `s`
  are dense in `s`, those lying in an open subset of `s` are dense in it.
* `TauCeti.nhdsWithin_closure_le_nhdsWithin_insert`: if the closure of `P` adds finitely many
  points, then near any point `w` it contains only `w` and points of `P`.
* `TauCeti.isOpen_setOf_mem_and_eventually_mem_of_closure_image_subset`: in the closure of the
  records `R '' S` of the points of `S`, adding only finitely many points not read back into `S`,
  the points read back into `S` are records, form an open set, and surround every point.
* `IsOpen.closure_sdiff_of_isClosed`: the closure of an open set with a closed subset removed.
* `TauCeti.interior_biUnion_of_isClosed_of_pairwiseDisjoint`: the interior of a finite union of
  pairwise-disjoint closed sets is the union of their interiors.
* `IsOpen.closure_sdiff_biUnion`: the closure of an open set with finitely many pairwise-disjoint
  closed subsets removed.
* `Dense.mem_of_nonempty_interior_closure_singleton`: a dense set stable under generization
  contains every point whose closure has nonempty interior.
* `Dense.frequently_mem_nhdsWithin`: a dense set occurs frequently in `𝓝[t] x` for any open set
  `t` whose filter `𝓝[t] x` is nontrivial.
* `Continuous.closure_image_of_dense`: the image of a dense set under a continuous map has the same
  closure as the whole range.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The interiors of `sᶜ` and `t` cover the space if and only if `t` is a neighbourhood of every
point of the closure of `s`. -/
theorem interior_compl_union_interior_eq_univ_iff {s t : Set X} :
    interior sᶜ ∪ interior t = univ ↔ closure s ⊆ interior t := by
  rw [interior_compl, ← compl_subset_iff_union, compl_compl]

/-- If the open set `U` contains the closed set `K`, the interiors of `U` and `Kᶜ` cover the
space. -/
theorem interior_union_interior_compl_eq_univ {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : interior U ∪ interior Kᶜ = univ := by
  rw [union_comm, interior_compl_union_interior_eq_univ_iff, hK.closure_eq, hU.interior_eq]
  exact hKU

section FiniteHoles

variable {ι : Type*}

end FiniteHoles

end TauCeti
