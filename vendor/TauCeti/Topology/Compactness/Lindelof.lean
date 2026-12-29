/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Compactness/Lindelof.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Compactness.Lindelof

/-!
# Products of Lindelöf spaces with compact spaces

The product `s ×ˢ t` of a Lindelöf set `s : Set X` and a compact set `t : Set Y` is Lindelöf
(`IsLindelof.prod_isCompact`). Each vertical slice `{x} ×ˢ t` is compact, so it is covered by
finitely many members of an open cover, and by the tube lemma (`generalized_tube_lemma_left`) so
is a whole tube `u ×ˢ t` around it. Countably many of these tubes cover `s ×ˢ t`, since `s` is
Lindelöf. Specializing to `univ` yields the whole-space instance
`TauCeti.lindelofSpace_prod_of_compactSpace`.

Products of two Lindelöf spaces need not be Lindelöf (the Sorgenfrey plane), so some
compactness assumption on one factor is needed. This is used for the levels `Xₙ × Δⁿ` of
geometric realizations, where `Δⁿ` is a topological simplex.

In a nonempty Lindelöf space, neighbourhoods `U x` of all points `x` are covered by the
neighbourhoods of a sequence of points (`TauCeti.exists_seq_iUnion_eq_univ_of_mem_nhds`), the
sequence form of `countable_cover_nhds` used to enumerate countable covers by local charts.

## References

* R. Engelking, *General Topology*, Revised and completed edition, Heldermann Verlag, 1989,
  Theorem 3.8.10.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A nonempty Lindelöf space in which each point `x` has a neighbourhood `U x` is covered by the
neighbourhoods `U (s n)` of a sequence of points `s n`. -/
theorem TauCeti.exists_seq_iUnion_eq_univ_of_mem_nhds [LindelofSpace X] [Nonempty X]
    {U : X → Set X} (hU : ∀ x, U x ∈ 𝓝 x) : ∃ s : ℕ → X, ⋃ n, U (s n) = univ := by
  obtain ⟨t, htc, ht⟩ := countable_cover_nhds hU
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ x : x ∈ ⋃ y ∈ t, U y)
  obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨y, hy⟩
  exact ⟨s, by rwa [biUnion_range] at ht⟩
