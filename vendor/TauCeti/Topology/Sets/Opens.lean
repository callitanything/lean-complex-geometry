/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
-- Modified copy of TauCeti/Topology/Sets/Opens.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Compactness.Compact

/-!
# Carrying a basis from families of sets to families of opens

A basis of a topological space is presented in two ways in Mathlib, and neither is canonical:
`TopologicalSpace.IsTopologicalBasis` takes a `Set (Set X)`, while `TopologicalSpace.Opens.IsBasis`
takes a `Set (Opens X)`. This file bridges the first form to the second, for consumers stated in
terms of `Opens` — the sheaf-theoretic ones, since `Opens X` is the category a presheaf on `X` is
indexed by.

## Main results

* `TopologicalSpace.Opens.infLELeftContinuousMap` and
  `TopologicalSpace.Opens.infLERightContinuousMap`: the bundled continuous inclusions of an
  open intersection into its two open sets.
* `TopologicalSpace.IsTopologicalBasis.isBasis_opens` : a basis presented as a family of sets
  yields one presented as a family of `Opens`.
* `TopologicalSpace.Opens.isClosed_setOf_not_exists` : the points with no open neighbourhood
  satisfying a given predicate form a closed set.
* `TopologicalSpace.Opens.exists_le_preimage_coe_eq` : every open subset of an open set `Ω`,
  viewed as a subspace, is the trace of an open set contained in `Ω`.
* `TopologicalSpace.Opens.exists_between_and_isCompact_closure` : in a locally compact regular
  space, a compact subset of an open set `U` lies in an open set with compact closure inside `U`;
  `TopologicalSpace.Opens.exists_mem_and_isCompact_closure` is the case of a point.
* `TopologicalSpace.Opens.le_iSup_iff_subset_iUnion` : an open set lies below the supremum of a
  family of open sets exactly when their underlying sets cover it.
* `TopologicalSpace.Opens.isBasis_setOf_exists_mem_subset` : the open sets contained in a member
  of an open cover form a basis.
* `TopologicalSpace.Opens.isEmpty_of_iSup_eq_top` : an empty family of open sets covers only the
  empty space.
* `TopologicalSpace.Opens.eq_bot_of_not_nonempty` : an open set with no points is the empty open
  set.
* `TopologicalSpace.Opens.isEmpty_bot` : the empty open set has no points.
* `TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top` : every member of a
  pairwise-disjoint open cover is clopen.
* `TopologicalSpace.Opens.isCompl_comap_iff` : the preimages of two open sets under a continuous
  map are complementary exactly when the range lies in their union and misses their intersection.
* `TopologicalSpace.Opens.coe_comap_prodSwap` : pulling back an open set `s ×ˢ t` along the swap
  of factors gives `t ×ˢ s`.
* `TopologicalSpace.Opens.instLocallyCompactSpace` : an open subset of a locally compact space is
  locally compact.
* `TopologicalSpace.Opens.sigmaCompactSpace_top` : the open subset `⊤` of a σ-compact space is
  σ-compact.
* `TopologicalSpace.Opens.IsBasis.exists_finset_sup_le_of_isCompact` : a compact subset of an
  open set has a neighbourhood inside it which is a finite union of basis members.
* `IsCompact.preimage_val_of_pairwise_disjoint` : a compact set covered by open sets meeting it in
  pairwise disjoint sets has compact preimage in each of them.
* `TopologicalSpace.Opens.IsBasis.insert_bot` : adjoining `⊥` to a basis gives a basis.
* `TopologicalSpace.Opens.coe_piObj` : a finite categorical product of open sets is their
  intersection.
-/

public section

namespace TopologicalSpace.IsTopologicalBasis

variable {X : Type*} [TopologicalSpace X]

end TopologicalSpace.IsTopologicalBasis

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X]

/-- An empty family of open sets covers only the empty space. -/
theorem isEmpty_of_iSup_eq_top {ι : Sort*} [IsEmpty ι] {U : ι → Opens X}
    (hcover : ⨆ i, U i = ⊤) : IsEmpty X :=
  ⟨fun x ↦ isEmptyElim (Opens.mem_iSup.1 (hcover ▸ Opens.mem_top x)).choose⟩

/-- An open subset of a locally compact space is locally compact. -/
instance instLocallyCompactSpace [LocallyCompactSpace X] (U : Opens X) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- The open subset `⊤` of a σ-compact space is σ-compact, being a closed subspace. -/
instance sigmaCompactSpace_top [SigmaCompactSpace X] : SigmaCompactSpace (⊤ : Opens X) :=
  IsClosed.sigmaCompactSpace (by simp)

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens.IsBasis

variable {X : Type*} [TopologicalSpace X] {B : Set (Opens X)}

/-- A compact subset of an open set has a neighbourhood which is a finite union of basis
members and is contained in that open set. -/
theorem exists_finset_sup_le_of_isCompact (hB : Opens.IsBasis B) {K : Set X}
    (hK : IsCompact K) {U : Opens X} (hKU : K ⊆ U) :
    ∃ s : Finset (Opens X), (∀ V ∈ s, V ∈ B) ∧ K ⊆ (s.sup id : Opens X) ∧ s.sup id ≤ U := by
  classical
  let C := {V : Opens X // V ∈ B ∧ V ≤ U}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun V : C ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) (fun x hx ↦ by
      obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hB (hKU hx)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV, hVU⟩, hxV⟩)
  refine ⟨s.image Subtype.val, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
    exact W.property.1
  · intro x hx
    obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hle : V.val ≤ (s.image Subtype.val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨V, hVs, rfl⟩)
    exact hle hxV
  · exact Finset.sup_le fun V hV ↦ by
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
      exact W.property.2

/-- Adjoining `⊥` to a basis of opens gives a basis. -/
theorem insert_bot (hB : Opens.IsBasis B) : Opens.IsBasis (insert ⊥ B) := by
  rw [Opens.IsBasis, Set.image_insert_eq, Opens.coe_bot]
  exact hB.insert_empty

end TopologicalSpace.Opens.IsBasis

end
