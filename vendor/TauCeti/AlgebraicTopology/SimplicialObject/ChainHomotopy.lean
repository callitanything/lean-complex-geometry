/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialObject/ChainHomotopy.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Naturality, vanishing, and homotopy equivalences for chain homotopies of simplicial objects

A simplicial homotopy `H` between morphisms of simplicial objects in a preadditive category
induces a chain homotopy `H.toChainHomotopy` between the induced morphisms of alternating face
map complexes. Its degree `n` component is, up to sign, the alternating sum of the maps `H.h i`.
This file records two consequences of that formula, checked one degree at a time, and upgrades
combinatorial simplicial homotopy equivalences to chain homotopy equivalences:

* `toChainHomotopy_hom_comm`: if the families of two simplicial homotopies commute with a pair
  of morphisms of simplicial objects, then the induced chain homotopy components commute with
  the induced chain maps;
* `comp_toChainHomotopy_hom_comp_eq_zero`: if every map `H.h i` vanishes after pre- and
  post-composition with fixed morphisms, then so does the induced chain homotopy component.
  The morphisms are arbitrary, so the target may be, for instance, a relative quotient complex
  that carries no simplicial structure;
* `CategoryTheory.SimplicialObject.HomotopyEquiv.toChainHomotopyEquiv`: a combinatorial simplicial
  homotopy equivalence induces a chain homotopy equivalence on alternating face map complexes.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology

open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y X' Y' : SimplicialObject C} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- If the families of two simplicial homotopies commute in degree `p` with a pair of morphisms
of simplicial objects, the induced chain homotopy components from degree `p` commute with the
induced chain maps. -/
lemma toChainHomotopy_hom_comm (H : Homotopy f g) (H' : Homotopy f' g') (u : X ⟶ X') (v : Y ⟶ Y')
    (p q : ℕ)
    (hu : ∀ i : Fin (p + 1), u.app (op ⦋p⦌) ≫ H'.h i = H.h i ≫ v.app (op ⦋p + 1⦌)) :
    ((alternatingFaceMapComplex C).map u).f p ≫ H'.toChainHomotopy.hom p q =
      H.toChainHomotopy.hom p q ≫ ((alternatingFaceMapComplex C).map v).f q := by
  rcases eq_or_ne (p + 1) q with rfl | h
  · simp [toChainHomotopy, Preadditive.comp_sum, Preadditive.sum_comp, hu]
  · simp [toChainHomotopy, h]

end CategoryTheory.SimplicialObject.Homotopy

end

public noncomputable section

open CategoryTheory AlgebraicTopology

universe v u

namespace CategoryTheory.SimplicialObject.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : SimplicialObject C}

end CategoryTheory.SimplicialObject.HomotopyEquiv

end
