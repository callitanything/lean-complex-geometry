/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Excisive.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Prod
public import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# Relative cubical chains of an excisive product of pairs

For topological pairs `P = (X, A)` and `Q = (Y, B)`, the relative cubical chains of the product
pair are the complex `N(P × Q) = N(X × Y) ⧸ (N(A × Y) + N(X × B))`
(`TopPair.cubicalChainComplexProd`), the target of the cross product of pairs
`N(X, A) ⊗ N(Y, B) ⟶ N(P × Q)`. This file compares it with the relative cubical chains of the
genuine pair `(X × Y, A × Y ∪ X × B)`, whose subspace is `TopPair.prodSubspace P Q`.

The chains supported in `A × Y` or in `X × B` are supported in their union, so the identity of
`X × Y` induces a comparison map (`TopPair.cubicalChainComplexProdComparison`)

`N(P × Q) ⟶ N(X × Y, A × Y ∪ X × B)`.

It is a quasi-isomorphism as soon as `A × Y` and `X × B` form an excisive couple, in the sense
that the excision map of pairs `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)`
(`TopPair.prodExcisionMap`) induces isomorphisms on relative singular homology
(`TopPair.quasiIso_cubicalChainComplexProdComparison_of_isIso`). The proof is the five lemma for
the morphism of short exact sequences

```
0 ⟶ N(A × Y, A × B)          ⟶ N(X × Y, X × B) ⟶ N(P × Q)                    ⟶ 0
          │ excision                  │ identity       │ comparison
0 ⟶ N(A × Y ∪ X × B, X × B) ⟶ N(X × Y, X × B) ⟶ N(X × Y, A × Y ∪ X × B) ⟶ 0
```

whose top row is `TopPair.shortExact_cubicalChainComplexProdShortComplex` and whose bottom row is
the sequence of the triple `X × B ⊆ A × Y ∪ X × B ⊆ X × Y`, short exact by the third isomorphism
theorem (`TauCeti.shortExact_of_isColimit_cokernelCofork`). Excision for a product of pairs
(`TopPair.isIso_singularHomologyMap_prodExcisionMap`) supplies the hypothesis when the interiors of
`A × Y` and `X × B` in their union cover it
(`TopPair.quasiIso_cubicalChainComplexProdComparison`), in particular when `A` and `B` are open
(`TopPair.quasiIso_cubicalChainComplexProdComparison_of_isOpen`).

Together with the Eilenberg–Zilber theorem for a product of pairs
(`TauCeti.quasiIso_cubicalCrossProductPair`), this makes the cross product of relative chains a
quasi-isomorphism onto the relative chains of `(X × Y, A × Y ∪ X × B)` for excisive couples: for
instance for the local homology `H(M × N, M × N ∖ {(x, y)})` of a product of manifolds, with `A`
and `B` the open complements of points. For the pair `(M, ∂M) × (N, ∂N)` of two manifolds with
boundary the subspaces are closed, and the excision hypothesis is the one to verify, for
instance through collars.

## Main definitions

* `TopPair.cubicalChainComplexProdComparison k P Q`: the comparison map
  `N(P × Q) ⟶ N(X × Y, A × Y ∪ X × B)`.

## Main results

* `TopPair.quasiIso_cubicalChainComplexProdComparison_of_isIso`: the comparison map is a
  quasi-isomorphism when the excision map induces isomorphisms on relative singular homology.
* `TopPair.quasiIso_cubicalChainComplexProdComparison`: the same when the interiors of `A × Y` and
  `X × B` cover `A × Y ∪ X × B`.
* `TopPair.quasiIso_cubicalChainComplexProdComparison_of_isOpen`: the same when `A` and `B` are
  open.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6 (excisive couples)
  and Chapter 5, Section 3 (the relative Künneth formula).
* A. Hatcher, *Algebraic Topology*, Section 3.B.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology

universe u

namespace TopPair

open TauCeti

variable (k : Type u) [Ring k] (P Q : TopPair.{u})

/-! ### The comparison map -/

/-- The **comparison map** `N(P × Q) ⟶ N(X × Y, A × Y ∪ X × B)` from the relative cubical chains
of the product of pairs `P = (X, A)` and `Q = (Y, B)` to those of the pair
`(X × Y, A × Y ∪ X × B)`, induced by the identity of `X × Y`: chains supported in `A × Y` or in
`X × B` are supported in their union. -/
def cubicalChainComplexProdComparison :
    P.cubicalChainComplexProd k Q ⟶ (ofSubset (P.prodSubspace Q)).cubicalChainComplex k :=
  cokernel.desc _ (cubicalChainComplexMap k (P.prodLeftToProdSubspace Q)) (by
    rw [← cubicalChainComplexMap_comp]
    -- The ambient map `A × Y ⟶ X × Y` factors through `A × Y ∪ X × B`.
    exact cubicalChainComplexMap_eq_zero_of_fac k _ (P.prodSubspaceInl Q) (by
      rw [Hom.fst_comp, prodLeftToProdSubspace_fst]
      exact P.prodSubspaceInl_comp_map Q))

/-- The comparison map is induced by the map of pairs `(X × Y, X × B) ⟶ (X × Y, A × Y ∪ X × B)`. -/
@[reassoc (attr := simp)]
theorem π_cubicalChainComplexProdComparison :
    cokernel.π _ ≫ P.cubicalChainComplexProdComparison k Q =
      cubicalChainComplexMap k (P.prodLeftToProdSubspace Q) :=
  cokernel.π_desc _ _ _

end TopPair
