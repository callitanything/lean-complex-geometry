/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/Chains.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative

/-!
# Relative singular chains supported along closed sets

For a subset `S` of a space `M`, the relative singular chain complex `C(M, M ∖ S)`
(`TauCeti.localChainComplex`) is the chain-level form of the local homology `Hₖ(M, M ∖ S)`
(`TauCeti.localHomology`). For `S ⊆ T` the identity of `M` induces the restriction chain map
`C(M, M ∖ T) ⟶ C(M, M ∖ S)` (`TauCeti.localChainRestriction`), so `S ↦ C(M, M ∖ S)` is
contravariant in `S`. In Pardon's construction of virtual fundamental classes, these complexes on
the closed, or compact, subsets of a space are the basic example of a homotopy K-sheaf: the
partial virtual complexes of an implicit atlas are relative chains of this form on its deformation
spaces, and the duality between the relative homology `H_(n-•)(M, M ∖ Z)` of a manifold and the
compactly supported Čech cohomology of the orientation sheaf on a closed set `Z` is proved from
these properties. This file proves the three properties (Pardon, Lemma A.6.3), all at the level
of chain complexes and for an arbitrary space `M`:

* **The empty set.** `C(M, M ∖ ∅) = C(M, M)` is zero, in particular acyclic
  (`TauCeti.isZero_localChainComplex_empty`).
* **Mayer–Vietoris.** For closed sets `S` and `T`, the sequence
  `C(M, M ∖ (S ∪ T)) ⟶ C(M, M ∖ S) ⊞ C(M, M ∖ T) ⟶ C(M, M ∖ (S ∩ T))`, with first map
  `(res, -res)` and second map `res + res`, has monomorphic first map
  (`TauCeti.mono_localChainMayerVietorisToBiprod`, for any `S` and `T`), and the second map
  induces a quasi-isomorphism from the cokernel of the first
  (`TauCeti.quasiIso_cokernelDesc_localChainMayerVietorisFromBiprod`). So the total complex of this
  three-term complex is acyclic. This is the relative Mayer–Vietoris sequence of the open sets
  `M ∖ S` and `M ∖ T` on chains
  (`TopCat.quasiIso_cokernelDesc_relativeMayerVietorisChainFromBiprod`).
* **Continuity.** For a directed decreasing family of closed sets `K i`, the complex
  `C(M, M ∖ ⋂ i, K i)` is the colimit of the complexes `C(M, M ∖ K i)` along the restriction maps
  (`TauCeti.isColimitMapCoconeSingularChainComplexComplPairCoconeIInter`): a singular simplex of
  `M ∖ ⋂ i, K i` has compact image, which misses some `K i`. This is an isomorphism of chain
  complexes, stronger than the quasi-isomorphism Pardon's axiom asks for. More generally the same
  holds for sets `K j ⊇ S` over any filtered category, getting smaller along its morphisms, such
  that every compact set disjoint from `S` misses some `K j`
  (`TauCeti.isColimitMapCoconeSingularChainComplexComplPairCocone`); in a Hausdorff space the
  neighbourhoods of `S` form such a family.

## Main definitions

* `TauCeti.localChainComplex R S`: the relative singular chains `C(M, M ∖ S)`.
* `TauCeti.localChainRestriction R h`: the restriction `C(M, M ∖ T) ⟶ C(M, M ∖ S)` for `S ⊆ T`.
* `TauCeti.localChainMayerVietorisToBiprod R S T`,
  `TauCeti.localChainMayerVietorisFromBiprod R S T`: the maps
  `C(M, M ∖ (S ∪ T)) ⟶ C(M, M ∖ S) ⊞ C(M, M ∖ T) ⟶ C(M, M ∖ (S ∩ T))`.
* `TauCeti.complPairDiagram hK`, `TauCeti.complPairCocone hK hSK`: the pairs `(M, M ∖ K j)` of
  sets `K j` over a category, getting smaller along its morphisms, and their cocone over the pair
  `(M, M ∖ S)` for `S ⊆ K j`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definition A.2.5 (homotopy K-sheaves) and
  Lemma A.6.3 (relative singular chains).
* A. Hatcher, *Algebraic Topology*, Section 2.2, the relative Mayer–Vietoris sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M]

/-! ### The chain complexes and their restriction maps -/

/-! ### The empty set -/

/-! ### Mayer–Vietoris -/

section MayerVietoris

variable (S T : Set M)

end MayerVietoris

/-! ### Continuity along decreasing families -/

section Family

variable {J : Type*} [Category J] {S : Set M} {K : J → Set M} (hK : ∀ ⦃i j⦄, (i ⟶ j) → K j ⊆ K i)
  (hSK : ∀ j, S ⊆ K j)

-- The bodies of the diagram and its cocone are exposed so that their values and maps are
-- definitionally the pairs `(M, M ∖ K j)` and the maps induced by the identity of `M`: modules
-- identifying their singular homology with local homology groups, such as
-- `LocalHomology/KSheaf.lean`, compare them componentwise by `Iso.refl`.
/-- The pairs `(M, M ∖ K j)` over a category `J` of sets `K j`, getting smaller along its
morphisms, with the maps induced by the identity of `M`. -/
@[expose, simps]
def complPairDiagram : J ⥤ TopPair.{w} where
  obj j := TopPair.ofSubset ((K j)ᶜ : Set (TopCat.of M))
  map f := TopPair.ofSubsetMap (𝟙 _) (compl_subset_compl.2 (hK f))
  map_id _ := TopPair.ofSubsetMap_id _
  map_comp _ _ := TopPair.ofSubsetMap_comp (𝟙 _) (𝟙 _) _ _ _

/-- The cocone of the pairs `(M, M ∖ K j)` over the pair `(M, M ∖ S)`, for sets `K j ⊇ S`, with
the maps induced by the identity of `M`. -/
@[expose, simps]
def complPairCocone : Cocone (complPairDiagram hK) where
  pt := TopPair.ofSubset (Sᶜ : Set (TopCat.of M))
  ι := { app j := TopPair.ofSubsetMap (𝟙 _) (compl_subset_compl.2 (hSK j))
         naturality _ _ _ :=
           (TopPair.ofSubsetMap_comp (𝟙 _) (𝟙 _) _ _ _).symm.trans (Category.comp_id _).symm }

variable [IsFiltered J] [HasColimitsOfShape J (Type w)]
  (hcpt : ∀ T : Set M, IsCompact T → Disjoint T S → ∃ j, Disjoint T (K j))
include hcpt

/-- **Relative singular chains along a set are the colimit along larger sets.** Let `K j ⊇ S` be
sets over a filtered category `J`, getting smaller along its morphisms, such that every compact
set disjoint from `S` misses some `K j`. Then the relative singular chain complex `C(M, M ∖ S)` is
the colimit of the complexes `C(M, M ∖ K j)`: on the ambient spaces the maps are identities, and a
compact subset of `M ∖ S` lies in some `M ∖ K j`. -/
def isColimitMapCoconeSingularChainComplexComplPairCocone :
    IsColimit (((TopPair.singularChainComplexFunctor A).obj R).mapCocone
      (complPairCocone hK hSK)) := by
  have hfst (j : J) : TopPair.Hom.fst ((complPairCocone hK hSK).ι.app j) = 𝟙 (TopCat.of M) :=
    TopPair.ofSubsetMap_fst _ _
  refine TopPair.isColimitMapCoconeSingularChainComplex R _ (fun j ↦ ?_) (fun T _ ↦ ?_)
    fun T hT ↦ ?_
  · rw [hfst]
    exact Topology.IsEmbedding.id
  · refine ⟨IsFiltered.nonempty.some, fun x _ ↦ ⟨x, ?_⟩⟩
    rw [hfst]
    rfl
  · obtain ⟨j, hj⟩ := hcpt _ (hT.image continuous_subtypeVal)
      (disjoint_left.2 fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property)
    exact ⟨j, fun x hx ↦ ⟨⟨x.val, disjoint_left.1 hj ⟨x, hx, rfl⟩⟩,
      Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)⟩⟩

end Family

variable {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {K : ι → Set M}
  (hK : Antitone K) (hKc : ∀ i, IsClosed (K i))

end TauCeti
