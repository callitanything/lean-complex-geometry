/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Empty.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

-- The comparison identifies the quotient transformation with its chain-complex map.
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

import all TauCeti.AlgebraicTopology.Singular.Relative

public import TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Relative singular homology of a space modulo the empty subspace

This file identifies the relative singular chains of `(X, ∅)` with the ordinary singular
chains of `X`.  The quotient map supplies the comparison, naturally in `X`, and applying homology
gives the corresponding natural isomorphism between ordinary and relative singular homology.

This is the quotient-chain comparison for the empty subspace, following the relative singular
chain construction in Eilenberg--Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
The formal infrastructure is Mathlib's relative simplicial chains: the comparison is the
quotient natural transformation `SSetPair.chainComplexFunctorπ`, and its invertibility for a
pair whose subcomplex is empty is Mathlib's `SSetPair.isIso_chainComplexπ`.

The singular simplicial set of an empty space has no simplices
(`TopCat.hasDimensionLT_toSSet_of_isEmpty`), so its singular chain modules vanish and are flat,
yielding degreewise flatness of `C(X; M)` whenever `M` is flat on nonempty `X`
(`TopCat.flat_singularChainComplex_X`). Likewise the singular simplicial set of the subspace of a
pair whose subspace is empty has no simplices (`TopPair.hasDimensionLT_toSSetPair_left_of_isEmpty`).
By Mathlib's `SSetPair.isIso_chainComplexπ` the quotient map `TopPair.singularHomologyπ` from
ambient to relative singular homology of such a pair is therefore an isomorphism, found by instance
resolution. Hence a map of pairs with empty subspaces is an isomorphism on ambient homology when
it is one on relative homology
(`TopPair.isIso_homologyMap_fst_of_isEmpty`).
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

/-- The singular simplicial set of an empty space has no simplices: a simplex has a value at a
vertex. -/
instance TopCat.hasDimensionLT_toSSet_of_isEmpty (X : TopCat.{w}) [IsEmpty X] :
    (TopCat.toSSet.obj X).HasDimensionLT 0 :=
  (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ ↦
    isEmptyElim (TopCat.toSSetObj₀Equiv σ)

namespace TopPair

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The singular simplicial set of an empty subspace has no simplices. -/
instance hasDimensionLT_toSSetPair_left_of_isEmpty (P : TopPair.{w}) [IsEmpty P.snd] :
    (toSSetPair.obj P).left.HasDimensionLT 0 :=
  inferInstanceAs ((TopCat.toSSet.obj P.snd).HasDimensionLT 0)

section Homology

variable [CategoryWithHomology C]

end Homology

end TopPair
