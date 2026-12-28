/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Path/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Path
import Mathlib.Topology.Subpath
import TauCeti.Data.Set.Function
import TauCeti.Topology.UnitInterval.Basic

/-!
# Basic facts about paths

## Main declarations

* `Path.trans_mem_of_mem`: a concatenation of two paths lying in a set lies in that set.
* `Path.image_Ioo_eq_range_sdiff_endpoints`: an injective path carries `(0, 1)` onto its range
  minus its endpoints.
* `Path.injective_symm_iff`: reversing a path preserves injectivity.
* `Path.injective_trans`: concatenating two injective paths that meet only at their shared endpoint
  yields an injective path.
* `Path.injective_trans_trans`: concatenating three injective paths whose adjacent pairs meet only
  at their shared endpoints and whose outer ranges are disjoint yields an injective path.
* `Path.firstHalf`, `Path.secondHalf`: the two halves of a path, cut at its midpoint, with
  `Path.firstHalf_trans_secondHalf`: their concatenation is the path itself.
* `Path.exists_last_mem_of_isClosed`: if a path meets a closed set, there is a last parameter in
  that set and every later parameter avoids it.
* `Path.exists_first_mem_of_isClosed`: if a path meets a closed set, there is a first parameter in
  that set and every earlier parameter avoids it.
* `Path.exists_injective_path_range_subset_inter_eq_singleton`: an injective path that starts
  outside a closed set and meets it admits an injective path from the same source with range
  contained in the original range and meeting the closed set only at its endpoint.
-/

public section

open Function Set

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- A concatenation of two paths lying in a set lies in that set. -/
theorem trans_mem_of_mem {x y z : X} (P : Path x y) (Q : Path y z) {s : Set X}
    (hP : ∀ t, P t ∈ s) (hQ : ∀ t, Q t ∈ s) : ∀ t, P.trans Q t ∈ s :=
  range_subset_iff.1 <| (Path.trans_range _ _).trans_subset <|
    union_subset (range_subset_iff.2 hP) (range_subset_iff.2 hQ)

variable {x y : X}

section Halves

variable {a b m : X}

end Halves

end Path
