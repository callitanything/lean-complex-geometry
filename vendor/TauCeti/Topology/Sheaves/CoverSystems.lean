/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/CoverSystems.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.ShrinkingLemma
public import TauCeti.Topology.Maps.IsInducing

/-!
# Small cofinal systems of open and compact covers

Point-neighborhood covers of a space `X : Type u` form a `u`-small system: their index type
is `X` itself. Every `u`-small open cover admits a refinement of this form, and pointwise
intersection supplies common refinements. On a compact space, the `u`-small system of covers
indexed by `ULift (Fin n)` is also cofinal. Compactness alone suffices; no separation axiom
is needed.

On a normal space, for a locally finite open cover `U`, for instance a finite one, and a choice of
a neighborhood `N x` of each point `x`, there is a point-neighborhood cover `W` with
`W x ⊆ U (r x) ∩ N x` whose overlaps are controlled by `U`: `x ∈ U (r z)` whenever `W x` meets
`W z`. This is the shrinking argument used to kill Čech cochains of locally zero presheaves by
refinement.

Both systems are preorders ordered towards finer covers. The relation remembers only the
existence of a refinement, whereas an actual refinement is a native `FormalCoproduct` morphism.
Consequently these preorders are filtered, hence connected, categories, without asserting
filteredness of the category of actual refinement functions. They provide small indexing
categories for colimits of cover-dependent invariants whose transition maps are independent of
refinement functions.
Finite covers retain repeated members and include the empty cover of the empty space.

Finite indexed covers by compact sets (`FiniteCompactCover X`) form the analogous refinement
preorder for K-presheaves. Pairwise intersections give common refinements on a Hausdorff space,
where compact sets are closed under finite intersections, and the single set `X` is a cover of a
compact space. On a compact Hausdorff space every finite open cover shrinks to a finite compact
cover with the same indices (`FiniteOpenCover.exists_compacts_subset`), and a choice of one is
`FiniteOpenCover.shrink`, whose members lie in those of the open cover
(`FiniteOpenCover.shrink_compacts_subset`). If a finite open cover `W'` refines `W` along `φ`,
there is a finite compact cover `L` indexed like `W` with `W.shrink i ≤ L i ⊆ W.opens i` and
`W'.shrink j ≤ L (φ j)` (`FiniteOpenCover.exists_compacts_shrink_le`).

The subtype `finiteRangePointCover X` consists of point-neighborhood covers with finitely many
distinct opens. It is nonempty and directed on every space. On compact spaces,
`PointOpenCover.exists_finiteRange_refinement` gives a finite-range refinement of every point
cover, and the inclusion `finiteRangePointCover.inclusion` is final.

Homeomorphisms transport point-neighborhood covers and actual refinements
(`PointOpenCover.mapHomeomorph`, `PointOpenCover.mapHomeomorphHom`) and identify the refinement
preorders (`Homeomorph.pointOpenCoverOrderIso`) and categories
(`Homeomorph.pointOpenCoverEquivalence`). For a homeomorphism `h` in `TopCat`, the original cover
refines the preimage along `h` of its transported cover (`Homeomorph.cechPullbackRefinement`).
An inducing map `f : X → Y` with closed range extends point covers of a nonempty `X` to point
covers of `Y` (`PointOpenCover.extend`), assigning to each point the extension
`f V ∪ (range f)ᶜ` of an open `V` of `X` (`Topology.IsInducing.extendOpens`); the inverse image
of the extended cover refines the original cover (`PointOpenCover.extendRefinement`).

The cover-refinement description follows the Stacks Project, Cohomology of Sheaves, §20.15
(tag 09UY). Finite cofinality is the compactness argument of J. Pardon, arXiv:1309.2370v6,
Appendix A, Lemma A.4.4, here without separation or local compactness assumptions.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

universe u v

namespace TauCeti.Topology

/-- An open neighborhood of each point, regarded as a cover indexed by the points themselves. -/
@[ext]
structure PointOpenCover (X : Type u) [TopologicalSpace X] where
  /-- The open neighborhood assigned to a point. -/
  opens : X → Opens X
  /-- Each point belongs to its assigned open. -/
  mem_opens (x : X) : x ∈ opens x

namespace PointOpenCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a point-neighborhood cover. -/
@[simps]
abbrev toFormalCoproduct (U : PointOpenCover X) : FormalCoproduct.{u} (Opens X) :=
  ⟨X, U.opens⟩

/-- The assigned neighborhoods cover the whole space. -/
theorem isOpenCover (U : PointOpenCover X) : IsOpenCover U.opens :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, U.mem_opens x⟩

/-- The refinement preorder points towards finer covers; it forgets the refinement function. -/
instance : Preorder (PointOpenCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Intersecting the neighborhoods at each point gives a common refinement. -/
def inter (U V : PointOpenCover X) : PointOpenCover X where
  opens x := U.opens x ⊓ V.opens x
  mem_opens x := ⟨U.mem_opens x, V.mem_opens x⟩

/-- The pointwise intersection refines the first cover. -/
theorem le_inter_left (U V : PointOpenCover X) : U ≤ U.inter V :=
  ⟨⟨id, fun _ ↦ homOfLE inf_le_left⟩⟩

/-- The pointwise intersection refines the second cover. -/
theorem le_inter_right (U V : PointOpenCover X) : V ≤ U.inter V :=
  ⟨⟨id, fun _ ↦ homOfLE inf_le_right⟩⟩

instance : IsDirectedOrder (PointOpenCover X) where
  directed U V := ⟨U.inter V, U.le_inter_left V, U.le_inter_right V⟩

instance : Inhabited (PointOpenCover X) := ⟨⟨fun _ ↦ ⊤, fun _ ↦ trivial⟩⟩

/-- As a nonempty directed preorder, the point-neighborhood covers form a connected category. -/
instance : IsConnected (PointOpenCover X) := IsFiltered.isConnected _

/-- Every small open cover admits a point-neighborhood refinement. This also applies to the
empty cover of the empty space: no nonempty index type is required. -/
theorem exists_refinement {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    ∃ V : PointOpenCover X,
      Nonempty (V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) := by
  classical
  choose a ha using hU.exists_mem
  exact ⟨⟨fun x ↦ U (a x), ha⟩, ⟨⟨a, fun _ ↦ 𝟙 _⟩⟩⟩

/-- **Point-neighborhood refinements with controlled overlaps.** On a normal space, for a locally
finite open cover `U`, for instance a finite one, and a neighborhood `N x` of each point `x`,
there is a point-neighborhood cover `W`, with `W x ⊆ U (r x)` and `W x ⊆ N x`, such that
`x ∈ U (r z)` whenever `W x` and `W z` meet. Thus a nonempty intersection `W x₀ ∩ ⋯ ∩ W xₙ` lies
in `W x₀`, whose point `x₀` lies in each `U (r xₖ)`. -/
theorem exists_refinement_mem_of_mem_of_mem [NormalSpace X] {ι : Type*}
    (U : ι → Opens X) (hU : IsOpenCover U) (hUf : LocallyFinite fun i ↦ (U i : Set X))
    {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x) :
    ∃ (W : PointOpenCover X) (r : X → ι), (∀ x, W.opens x ≤ U (r x) ∧ ↑(W.opens x) ⊆ N x) ∧
      ∀ x y z, y ∈ W.opens x → y ∈ W.opens z → x ∈ U (r z) := by
  -- shrink `U` to opens `v i` with `closure (v i) ⊆ U i`, and choose `x ∈ v (r x)`
  obtain ⟨v, hvU, hvo, hvc⟩ := exists_iUnion_eq_closure_subset (u := fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) hUf.point_finite hU.iSup_set_eq_univ
  choose r hr using fun x : X ↦ Set.mem_iUnion.1 (hvU ▸ Set.mem_univ x)
  -- `W x` lies in `v (r x)` and in `N x`, and misses every `closure (v i)` not containing `x`
  have key (x : X) : ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, y ∈ v (r x) ∧ y ∈ N x ∧
      ∀ i, x ∉ closure (v i) → y ∉ closure (v i) := by
    -- the closures `closure (v i) ⊆ U i` form a locally finite family of closed sets
    have h : ∀ᶠ y in 𝓝 x, ∀ i, x ∉ closure (v i) → y ∉ closure (v i) :=
      Filter.mem_of_superset ((hUf.subset hvc).iInter_compl_mem_nhds (fun _ ↦ isClosed_closure) x)
        fun y hy i hx ↦ Set.mem_iInter₂.1 hy i hx
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 <|
      Filter.inter_mem ((hvo _).mem_nhds (hr x)) (Filter.inter_mem (hN x) h)
    exact ⟨⟨t, hto⟩, hxt, ht⟩
  choose W hxW hW using key
  refine ⟨⟨W, hxW⟩, r, fun x ↦ ⟨fun y hy ↦ hvc _ (subset_closure (hW x y hy).1),
    fun y hy ↦ (hW x y hy).2.1⟩, fun x y z hx hz ↦ hvc _ ?_⟩
  -- `y ∈ v (r z)` lies in `closure (v (r z))`, which `W x` would miss unless it contains `x`
  by_contra h
  exact (hW x y hx).2.2 _ h (subset_closure (hW z y hz).1)

variable {Y : Type v} [TopologicalSpace Y]

end PointOpenCover

section Extend

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

namespace PointOpenCover

end PointOpenCover

end Extend

/-- A finite indexed open cover. The lifted index type lives in the universe of `X`, so the
collection of all these covers is small in that same universe. Repetitions are allowed. -/
@[ext]
structure FiniteOpenCover (X : Type u) [TopologicalSpace X] where
  /-- The number of indexed members, possibly zero. -/
  n : ℕ
  /-- The indexed opens; different indices may name the same open. -/
  opens : ULift.{u} (Fin n) → Opens X
  /-- The members cover the whole space. -/
  isOpenCover : IsOpenCover opens

namespace FiniteOpenCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a finite indexed cover. -/
@[simps]
abbrev toFormalCoproduct (U : FiniteOpenCover X) : FormalCoproduct.{u} (Opens X) :=
  ⟨ULift (Fin U.n), U.opens⟩

/-- Finite covers are ordered towards finer covers, forgetting the refinement function. -/
instance : Preorder (FiniteOpenCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Any cover with a finite index type can be enumerated by a lifted `Fin n`, preserving the
entire indexed family up to a native formal-coproduct isomorphism. -/
theorem exists_iso {ι : Type u} [Finite ι] (U : ι → Opens X) (hU : IsOpenCover U) :
    ∃ V : FiniteOpenCover X,
      Nonempty (V.toFormalCoproduct ≅ FormalCoproduct.mk ι U) := by
  classical
  let := Fintype.ofFinite ι
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι :=
    Equiv.ulift.trans (Fintype.equivFin ι).symm
  let V : FiniteOpenCover X :=
    ⟨Fintype.card ι, fun i ↦ U (e i), e.iSup_comp.trans hU.iSup_eq_top⟩
  exact ⟨V, ⟨FormalCoproduct.isoOfComponents e (fun _ ↦ Iso.refl _)⟩⟩

/-- The members of a finite indexed cover isomorphic to a family `W` are members of `W`: the
member at `i` is the member of `W` at the image of `i`. -/
theorem opens_eq_of_iso {ν : Type u} {W : ν → Opens X} {T : FiniteOpenCover X}
    (e : T.toFormalCoproduct ≅ FormalCoproduct.mk ν W) (i : ULift.{u} (Fin T.n)) :
    T.opens i = W (e.hom.f i) := by
  have h : e.inv.f (e.hom.f i) = i := congrArg (fun φ ↦ φ.f i) e.hom_inv_id
  have h' := leOfHom (e.inv.φ (e.hom.f i))
  rw [h] at h'
  exact le_antisymm (leOfHom (e.hom.φ i)) h'

/-- On a compact space every small open cover admits a finite indexed refinement. The finite
subcover is enumerated without excluding the empty subcover. -/
theorem exists_refinement [CompactSpace X] {ι : Type u} (U : ι → Opens X)
    (hU : IsOpenCover U) :
    ∃ V : FiniteOpenCover X,
      Nonempty (V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) := by
  obtain ⟨s, hs⟩ := hU.exists_finite_of_compactSpace
  obtain ⟨V, ⟨e⟩⟩ := exists_iso (fun i : s ↦ U i) hs
  exact ⟨V, ⟨e.hom ≫ ⟨Subtype.val, fun _ ↦ 𝟙 _⟩⟩⟩

/-- Any two finite covers have a common finite refinement, without a compactness hypothesis. -/
instance : IsDirectedOrder (FiniteOpenCover X) where
  directed U V := by
    let W (i : ULift.{u} (Fin U.n) × ULift.{u} (Fin V.n)) := U.opens i.1 ⊓ V.opens i.2
    have hW : ⨆ i, W i = ⊤ := by
      dsimp [W]
      rw [← iSup_inf_iSup, U.isOpenCover.iSup_eq_top, V.isOpenCover.iSup_eq_top, inf_top_eq]
    obtain ⟨T, ⟨e⟩⟩ := exists_iso W hW
    exact ⟨T, ⟨e.hom ≫ ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩⟩,
      ⟨e.hom ≫ ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩⟩⟩

end FiniteOpenCover

namespace FiniteCompactCover

variable {X : Type u} [TopologicalSpace X]

end FiniteCompactCover

namespace finiteRangePointCover

variable {X : Type u} [TopologicalSpace X]

end finiteRangePointCover

end TauCeti.Topology
