/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

/-!
# Relative cubical chains of a product of pairs

For topological pairs `P = (X, A)` and `Q = (Y, B)`, the relative cubical chains of the product
pair `P × Q = (X × Y, A × Y ∪ X × B)` are the chains of `X × Y` modulo the chains supported in
`A × Y` or in `X × B`:

`N(P × Q) = N(X × Y) ⧸ (N(A × Y) + N(X × B))`.

We realize this complex (`TopPair.cubicalChainComplexProd`) as the cokernel of the map
`N(A × Y, A × B) ⟶ N(X × Y, X × B)` of relative chains induced by the inclusion of pairs. This map
is a monomorphism (`TopPair.mono_cubicalChainComplexMap_prodLeftMap`): a normalized chain of
`X × Y` supported both in `A × Y` and in `X × B` is supported in their intersection `A × B`
(`TauCeti.NormalizedCubicalChain.supportedIn_inter`). So the sequence

`0 ⟶ N(A × Y, A × B) ⟶ N(X × Y, X × B) ⟶ N(P × Q) ⟶ 0`

is short exact (`TopPair.shortExact_cubicalChainComplexProdShortComplex`). The complex is
functorial in both pairs (`TopPair.cubicalChainComplexProdMap`).

No hypothesis is placed on the subspaces. When `A × Y` and `X × B` form an excisive couple, for
instance when `A` and `B` are open, the homology of `N(P × Q)` is the relative homology of
`(X × Y, A × Y ∪ X × B)`
(`TopPair.quasiIso_cubicalChainComplexProdComparison_of_isIso`, in
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Excisive`). When `A` and `B` are
open, this is the relative singular homology of `(X × Y, A × Y ∪ X × B)`
(`TauCeti.quasiIso_cubicalChainComplexProdToSingular`, in
`TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Excisive`).

## Main definitions

* `TopPair.cubicalChainComplexProd k P Q`: the relative cubical chains `N(P × Q)` of a product of
  pairs.
* `TopPair.cubicalChainComplexProdShortComplex k P Q`: the sequence
  `N(A × Y, A × B) ⟶ N(X × Y, X × B) ⟶ N(P × Q)`.
* `TopPair.cubicalChainComplexProdMap k P Q f g`: the map induced by maps of pairs `f` and `g`.

## Main results

* `TopPair.mono_cubicalChainComplexMap_prodLeftMap`: `N(A × Y, A × B) ⟶ N(X × Y, X × B)` is a
  monomorphism.
* `TopPair.shortExact_cubicalChainComplexProdShortComplex`: the sequence above is short exact.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, *Algebraic Topology*, Section 3.B.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Limits

universe u

namespace TopPair

open TauCeti

variable (k : Type u) [Ring k] (P Q : TopPair.{u})

/-- The **relative cubical chains of a product of pairs** `P × Q = (X × Y, A × Y ∪ X × B)`, for
`P = (X, A)` and `Q = (Y, B)`: the chains of `X × Y` modulo those supported in `A × Y` or in
`X × B`, realized as the cokernel of `N(A × Y, A × B) ⟶ N(X × Y, X × B)`. -/
abbrev cubicalChainComplexProd : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map))

/-- A map of pairs `(A × Y, A × B) ⟶ (X × Y, X × B)` followed by a product of maps of pairs is the
product of maps of pairs followed by the inclusion `(A' × Y', A' × B') ⟶ (X' × Y', X' × B')`. -/
private theorem cubicalChainComplexMap_prodLeftMap_comm {P' Q' : TopPair.{u}} (f : P ⟶ P')
    (g : Q ⟶ Q') :
    cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map) ≫
        cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)) =
      cubicalChainComplexMap k (prodLeftMap g (Hom.snd f)) ≫
        cubicalChainComplexMap k (prodLeftMap (𝟙 Q') P'.map) := by
  rw [← cubicalChainComplexMap_comp, ← cubicalChainComplexMap_comp, ← prodLeftMap_comp,
    ← prodLeftMap_comp, Category.id_comp, Category.comp_id, Hom.w]

/-- The map of relative cubical chains of products of pairs `N(P × Q) ⟶ N(P' × Q')` induced by
maps of pairs `f : P ⟶ P'` and `g : Q ⟶ Q'`. -/
def cubicalChainComplexProdMap {P' Q' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    P.cubicalChainComplexProd k Q ⟶ P'.cubicalChainComplexProd k Q' :=
  cokernel.map _ _ (cubicalChainComplexMap k (prodLeftMap g (Hom.snd f)))
    (cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)))
    (cubicalChainComplexMap_prodLeftMap_comm k P Q f g).symm

/-- The map of chains of products of pairs is induced by the map of relative chains
`N(X × Y, X × B) ⟶ N(X' × Y', X' × B')`. -/
@[reassoc (attr := simp)]
theorem π_cubicalChainComplexProdMap {P' Q' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    cokernel.π _ ≫ cubicalChainComplexProdMap k P Q f g =
      cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)) ≫ cokernel.π _ := by
  simp [cubicalChainComplexProdMap]

end TopPair
