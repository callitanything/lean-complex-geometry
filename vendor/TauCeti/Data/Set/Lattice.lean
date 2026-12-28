/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Set/Lattice.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Indexed unions and intersections of sets

A set defined by a condition `Φ` on the tuple of values of a family of functions is the union,
over the tuples satisfying `Φ`, of the fibres of the family over those tuples.

The union of the binary family `![U, V]` is `U ∪ V`.

For pairwise disjoint sets `C`, the union `⋃ j, C j` splits into the earlier sets, the `k`-th set
and the later sets, and these pieces are disjoint.

## Main results

* `Set.iUnion_vecCons_pair`: the union of a family of two sets.
* `TauCeti.setOf_apply_eq_biUnion_iInter`:
  `{x | Φ (g · x)} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i}`.
* `TauCeti.exists_notMem_succ_of_notMem_iInter`: a point outside the intersection of a decreasing
  sequence of sets lies outside `K (k + 1)` for some `k`.
* `TauCeti.exists_map_eq_of_notMem`: a map taking the eventual value of maps which stabilize outside
  a decreasing sequence of sets, with a prescribed value on the intersection.
* `TauCeti.exists_forall_of_antitone`: along a decreasing sequence of sets with empty
  intersection, one value at each point meets, at every stage containing the point, each
  condition that can be met together with the earlier ones.
* `TauCeti.iUnion_eq_union_of_pairwise_disjoint`: the decomposition of `⋃ j, C j` for pairwise
  disjoint `C` and the disjointness of its three pieces.
* `TauCeti.sUnion_sep_subset_eq_inter`: for a family of sets each contained in or disjoint from `s`,
  the union of those contained in `s` is `s ∩ ⋃₀ 𝒞`.
-/

public section

open Function Set

/-- The union of the binary family `![U, V]` is `U ∪ V`. -/
@[simp]
theorem Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]

namespace TauCeti

end TauCeti
