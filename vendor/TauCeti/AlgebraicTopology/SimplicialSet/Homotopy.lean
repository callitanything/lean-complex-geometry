/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialSet/Homotopy.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Homotopies of simplicial sets and of pairs of simplicial sets

This file supplements `Mathlib/AlgebraicTopology/SimplicialSet/Homotopy.lean` with API for
simplicial homotopies `SSet.Homotopy`, and defines homotopies of morphisms of pairs.

## The cylinder

* `SSet.whiskerLeft_stdSimplex_δ_one`, `SSet.whiskerLeft_stdSimplex_δ_zero`: the two faces
  `X ⊗ Δ[0] ⟶ X ⊗ Δ[1]` are the ends `ι₀` and `ι₁` of the cylinder, after the projection to `X`;
  `SSet.fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one` and `_zero` state the same after
  the inverse isomorphism `X ≅ X ⊗ Δ[0]`.
* `SSet.whiskerLeft_horn_one_ι`: the inclusion
  `X ⊗ Λ[1, k] ⟶ X ⊗ Δ[1]` factors through the constant interval coordinate at `k`.
* `SSet.lift_const_zero_eq_comp_ι₀`, `SSet.lift_const_one_eq_comp_ι₁`: a map into the cylinder
  which is constant on the interval factors through an end.
* `SSet.range_ι₀_inf_range_ι₁`: the two ends of the cylinder are disjoint.
* `SSet.verticalEdge`: the edge `{v} × Δ[1]` of the cylinder over a vertex `v`, along which a
  homotopy moves the image of `v`; its endpoints are `(v, 0)` and `(v, 1)`
  (`SSet.δ_one_verticalEdge` and `SSet.δ_zero_verticalEdge`).

## Constructions on homotopies

* `SSet.Homotopy.mk'`: the homotopy given by a morphism on the cylinder with prescribed ends.
* `SSet.Homotopy.precomp`, `SSet.Homotopy.postcomp`: composition of a homotopy with a map.
* `SSet.Homotopy.curry`, `SSet.Homotopy.uncurry`: homotopies correspond under the tensor-hom
  adjunction.
* `SSet.Homotopy.op`: opposite reverses a simplicial homotopy.
  `SSet.lift_const_id_comp_opIso_inv` describes its restriction to a vertical edge.
* `SSet.stdSimplex.contractionLast`: the dual standard-simplex contraction, from the identity
  to the constant map at the last vertex, fixing that vertex. For `Δ[1]` it is maximum.
* `SSet.Homotopy.ulift`, `SSet.Homotopy.ofUlift`, `SSet.Homotopy.uliftEquiv`: homotopies
  transport bijectively along `SSet.uliftFunctor`.
* `SSet.ihomEdgeEquiv`: the vertices of the simplicial set `Fun(X, Z) = (ihom X).obj Z` are the
  maps `X ⟶ Z` (`SSet.ihomObj₀Equiv`, from
  `TauCeti/AlgebraicTopology/SimplicialSet/InternalHom/Basic.lean`), and its edges between two such
  vertices are the homotopies between them.

## The combinatorial homotopy

For the combinatorial homotopy `h` that `SSet.Homotopy.toSimplicialObjectHomotopy` extracts from a
homotopy from `f` to `g`, the file records

* a formula for its values (`SSet.Homotopy.toSimplicialObjectHomotopy_h_apply`);
* its compatibility with a commuting square of homotopies
  (`SSet.Homotopy.toSimplicialObjectHomotopy_h_comm`), which is what makes the chain homotopies of
  the absolute case descend to relative chains;
* where it starts: the initial vertex of `h i x` is the image under `f` of the initial vertex of
  `x`, the first edge of `h (i + 1) x` is the image under `f` of the first edge of `x`, and the
  first edge of `h 0 x` is the track `h 0 x₀` of the initial vertex `x₀` of `x`.  These are what a
  construction transporting data along the initial vertices of simplices, such as twisted chains,
  needs to lift the combinatorial homotopy.

## Homotopies of pairs

A homotopy between morphisms of a pair of simplicial sets, `SSetPair.Homotopy`, consists of a
homotopy on the subcomplexes and a homotopy on the total complexes which agree on the
subcomplexes.  This is the simplicial analogue of `TopPair.Homotopy` in
`Mathlib/Topology/Category/TopPair.lean` (J. Scharmberg), with the same two homotopies and the
same whiskered commuting square.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped Simplicial

universe w w'

namespace SSet

end SSet

namespace SSet.Homotopy

variable {X Y X' Y' : SSet.{w}} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}

/-- The combinatorial homotopy extracted from a simplicial homotopy sends an `n`-simplex `x` to
the value of the homotopy at the pair formed by the `i`-th degeneracy of `x` and the `n + 1`-simplex
of `Δ[1]` taking the value `0` exactly `i + 1` times. -/
lemma toSimplicialObjectHomotopy_h_apply (H : SSet.Homotopy f g) {n : ℕ} (i : Fin (n + 1))
    (x : X _⦋n⦌) :
    H.toSimplicialObjectHomotopy.h i x =
      H.h.app (op ⦋n + 1⦌) ⟨X.map (SimplexCategory.σ i).op x,
        stdSimplex.objMk₁ i.succ.castSucc⟩ := rfl

/-- Simplicial homotopies which fit into a commutative square induce compatible families of
morphisms `Xₙ ⟶ Y'ₙ₊₁`. -/
lemma toSimplicialObjectHomotopy_h_comm (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (hu : u ▷ Δ[1] ≫ H'.h = H.h ≫ v) (n : ℕ) (i : Fin (n + 1)) :
    u.app (op ⦋n⦌) ≫ H'.toSimplicialObjectHomotopy.h i =
      H.toSimplicialObjectHomotopy.h i ≫ v.app (op ⦋n + 1⦌) := by
  ext x
  simp only [TypeCat.Fun.toFun_apply, CategoryTheory.comp_apply,
    toSimplicialObjectHomotopy_h_apply, ← NatTrans.naturality_apply u]
  exact congr(($hu).app _ ⟨X.map (SimplexCategory.σ i).op x, stdSimplex.objMk₁ i.succ.castSucc⟩)

end SSet.Homotopy

namespace SSet

section MappingSpace

open MonoidalClosed

variable {X Z : SSet.{w}} (f g : X ⟶ Z)

end MappingSpace

end SSet

namespace SSetPair

/-- A homotopy between morphisms of pairs of simplicial sets consists of a homotopy on the
subcomplexes and a homotopy on the total complexes which agree on the subcomplexes. -/
@[ext]
structure Homotopy {P P' : SSetPair.{w}} (f g : P ⟶ P') where
  /-- The homotopy on the subcomplexes. -/
  left : SSet.Homotopy f.left g.left
  /-- The homotopy on the total complexes. -/
  right : SSet.Homotopy f.right g.right
  /-- The two homotopies agree on the subcomplexes. -/
  w : P.hom ▷ Δ[1] ≫ right.h = left.h ≫ P'.hom

end SSetPair

namespace SSet.stdSimplex

end SSet.stdSimplex
