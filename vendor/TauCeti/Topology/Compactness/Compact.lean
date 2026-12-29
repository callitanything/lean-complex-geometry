/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Compactness/Compact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Maps.IsInducing

/-!
# Compactness utilities

General lemmas about compact and σ-compact subsets of topological spaces, limits along
ultrafilters of families eventually in a compact set, compact unions of a compact set `L`
with a family of compact sets eventually contained in every open neighbourhood of `L`
(`IsCompact.union_iUnion_of_eventually_subset`), and compact sets containing a whole sequence
that eventually lies in a compact set (`IsCompact.exists_isCompact_forall_mem_of_eventually_mem`),
cluster points over `b` of maps whose graph frequently meets a compact set along a filter
`l ≤ 𝓝 b` (`IsCompact.exists_mem_mapClusterPt_of_frequently_prodMk_mem`), families whose values
tend to the cocompact filter, whose images therefore lie in no fixed compact set, and passing from
constants valid near each point of a compact set to one constant valid on all of it, also for
eventual bounds along a filter (`IsCompact.exists_eventually_forall_le_of_forall`), and for
positive multipliers `c` with `c * g ≤ h` near each point, one of which then works on a
neighbourhood of the set (`IsCompact.exists_pos_eventually_nhdsSet_mul_le`). A property of
sets that holds for the empty set and passes to unions of two compact sets holds for a compact set
`A` once each point of `A` has a compact neighbourhood within `A` with the property
(`IsCompact.induction_on_isCompact`); this glues local data along a compact set. Maps converging
continuously on a compact set eventually map it into any open set containing the image under the
limit (`IsCompact.eventually_forall_mem_of_tendsto_prod_nhds`), also when the convergence is only
within the compact set (`IsCompact.eventually_forall_mem_of_tendsto_prod_nhdsWithin`), and the
same holds for a family jointly continuous within `P × s` along `{p₀} × K` with `K ⊆ s`
(`IsCompact.eventually_forall_mem_of_continuousWithinAt`). A property that eventually holds
along a filter on a neighbourhood of each point of a compact set eventually holds on one open set
containing it (`IsCompact.exists_isOpen_eventually_forall`). If `F (x, p) → x` along `𝓝 x ×ˢ l`
for each point `x` of a compact set `K`, a single set `V ∈ l` moves every point of `K` within a
member of a given cover by neighbourhoods (`IsCompact.lebesgue_number_lemma_of_tendsto`).
The fibres over `w` of a closed set `C ⊆ P × X` that near `w₀` all lie in a fixed compact set are
eventually contained in every open neighbourhood of the fibre over `w₀`
(`IsClosed.eventually_preimage_prodMk_subset`). A compact set `K` inside an open set `O ⊆ P × X`,
with `P` Hausdorff, has one open `V ⊆ X` lying between the fibres of `K` and of `O` over all
parameters near a given one (`IsCompact.exists_isOpen_eventually_preimage_prodMk_subset`).
Swapping the factors of a product exchanges the compactness of `Prod.swap ⁻¹' s ∩ t ×ˢ u` and of
`s ∩ u ×ˢ t` (`TauCeti.isCompact_preimage_swap_inter_prod_iff`).

A continuous injection on a compact set `K` with values in a Hausdorff space restricts to a closed
embedding of `K` (`IsCompact.isClosedEmbedding_domRestrict`). So neighbourhoods of a point of `K`
(`IsCompact.exists_mem_nhds_inter_preimage_subset`), convergence to a point of `K` of a family
eventually in `K` (`IsCompact.tendsto_nhds_of_tendsto_comp`) and limits of maps whose values
eventually lie in `K` (`IsCompact.exists_tendsto_of_tendsto_comp`) can be read through it. These
are the versions, for compact sets, of the results for an inducing restriction in
`TauCeti.Topology.Maps.IsInducing`. Without injectivity, the points of `K` mapped near `y` still
lie in any open set containing the points of `K` mapped to `y`
(`IsCompact.exists_mem_nhds_inter_preimage_subset_of_forall_eq`).

A nonempty compact set totally ordered by specialization contains a point specializing all of its
points (`IsCompact.exists_forall_specializes`).

If two functions agree off a compact set, compactness of a closed sublevel passes from one to the
other (`IsCompact.setOf_le_of_eqOn_compl`).

The part of a compact set lying in one member of a cover by open sets meeting it in pairwise
disjoint sets is compact (`IsCompact.inter_of_subset_iUnion`); so is the preimage of the compact
set under each member of a family of open embeddings whose ranges form such a cover
(`IsCompact.preimage_of_subset_iUnion_range`).

If a map `G` has an inverse `Φ` continuous on a compact set `A`, with values in `W`, the part of `W`
that `G` sends into `A` is the compact image `Φ '' A`, even when `G` is not continuous
(`IsCompact.inter_preimage_of_continuousOn_inverse`). This reads compact subsets of a coordinate
ball back on a manifold through the inverse chart.

A continuous map from a compact space to a T1 space preserves nonempty downward directed
intersections of closed sets (`Continuous.image_iInter_of_isClosed`).
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- **Induction over a compact set along compact pieces.** Let `P` be a property of sets that
holds for the empty set and passes from compact sets `S` and `T` to `S ∪ T`. If every point of a
compact set `A` has a neighbourhood within `A` which is a compact subset of `A` with property `P`,
then `A` has property `P`. Unlike `IsCompact.induction_on`, `P` need not pass to subsets, and it is
only used along compact sets. -/
theorem _root_.IsCompact.induction_on_isCompact {A : Set X} (hA : IsCompact A) {P : Set X → Prop}
    (hempty : P ∅) (hunion : ∀ S T : Set X, IsCompact S → IsCompact T → P S → P T → P (S ∪ T))
    (hloc : ∀ x ∈ A, ∃ K ∈ 𝓝[A] x, K ⊆ A ∧ IsCompact K ∧ P K) : P A := by
  -- Induct over `A`: the part of `A` in `t` lies in a compact `K ⊆ A` with property `P`.
  obtain ⟨K, -, hAK, hKA, hK⟩ : ∃ K, IsCompact K ∧ A ∩ A ⊆ K ∧ K ⊆ A ∧ P K := by
    refine hA.induction_on (p := fun t ↦ ∃ K, IsCompact K ∧ t ∩ A ⊆ K ∧ K ⊆ A ∧ P K)
      ⟨∅, isCompact_empty, by simp, empty_subset _, hempty⟩
      (fun s t hst ⟨K, hKc, htK, hKA, hK⟩ ↦
        ⟨K, hKc, (inter_subset_inter_left _ hst).trans htK, hKA, hK⟩)
      (fun s t ⟨K, hKc, hsK, hKA, hK⟩ ⟨K', hK'c, htK', hK'A, hK'⟩ ↦
        ⟨K ∪ K', hKc.union hK'c, union_inter_distrib_right s t A ▸ union_subset_union hsK htK',
          union_subset hKA hK'A, hunion K K' hKc hK'c hK hK'⟩) fun x hx ↦ ?_
    obtain ⟨K, hK, hKA, hKc, hPK⟩ := hloc x hx
    exact ⟨K, hK, K, hKc, inter_subset_left, hKA, hPK⟩
  rwa [subset_antisymm hKA (inter_self A ▸ hAK)] at hK

/-- The points of a compact set `C` that a map continuous on `C` sends into a closed set `K` form
a compact set. -/
theorem _root_.IsCompact.inter_preimage {Y : Type*} [TopologicalSpace Y] {C : Set X}
    {K : Set Y} {Φ : X → Y} (hC : IsCompact C) (hΦ : ContinuousOn Φ C) (hK : IsClosed K) :
    IsCompact (C ∩ Φ ⁻¹' K) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  rw [← Subtype.image_preimage_coe]
  exact (hK.preimage hΦ.domRestrict).isCompact.image continuous_subtypeVal

/-- A compact set contains no infinite subset all of whose subsets are closed: such a subset would
be closed, hence compact, and discrete. -/
theorem _root_.IsCompact.finite_of_forall_isClosed {K S : Set X}
    (hK : IsCompact K) (hSK : S ⊆ K) (hS : ∀ T ⊆ S, IsClosed T) : S.Finite := by
  have hd : IsDiscrete S :=
    isDiscrete_iff_forall_mem_exists_isClosed.2 fun T hT ↦
      ⟨T, hS T hT, Set.inter_eq_left.2 hT⟩
  exact (hK.of_isClosed_subset (hS S subset_rfl) hSK).finite hd

section TubeLemma

variable {α E P : Type*} [TopologicalSpace α] [CompactSpace α] [TopologicalSpace E]
  [TopologicalSpace P] {ι : α → P} {W : Set (E × P)}

/-- If `W` is open and `ι` is continuous on a compact space, the set of parameters `x` with
`{x} × ι(α) ⊆ W` is open. -/
theorem isOpen_forall_prodMk_mem (hι : Continuous ι) (hW : IsOpen W) :
    IsOpen {x : E | ∀ y, (x, ι y) ∈ W} :=
  isOpen_iff_eventually.2 fun _ hx₀ ↦
    ((isCompact_range hι).eventually_forall_of_forall_eventually (P := fun x p ↦ (x, p) ∈ W)
      (Set.forall_mem_range.2 fun y ↦ hW.mem_nhds (hx₀ y))).mono
        fun _ h y ↦ h _ (Set.mem_range_self y)

end TubeLemma

end TauCeti

end
