/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/AlternatingCofaceMapComplex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.BigOperators.AlternatingSum
public import Mathlib.AlgebraicTopology.SimplicialObject.Op

/-!
# The alternating coface map complex: differential, augmentation and reversal

This file adds API to Mathlib's alternating coface map complex
`AlgebraicTopology.alternatingCofaceMapComplex`, the cochain complex with the alternating sums
of cofaces as differentials.

* Mathlib describes the differential of the alternating face map complex of a simplicial object
  (`AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq`). The cosimplicial counterpart
  `AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_eq` states that the differential of the
  alternating coface map complex of a cosimplicial object in a preadditive category is the
  alternating sum `∑ᵢ (-1)ⁱ δⁱ` of the cofaces. For a cosimplicial abelian group it is evaluated
  at a cochain (`AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_hom_apply`).
* `AlgebraicTopology.AlternatingCofaceMapComplex.sum_zsmul_comp_sum_zsmul_eq_zero` shows that the
  alternating sums of any family of coface maps satisfying the first cosimplicial identity compose
  to zero, without codegeneracies. This builds cochain complexes, such as the Davydov–Yetter
  complex, whose cofaces are given explicitly.
* `AlgebraicTopology.AlternatingCofaceMapComplex.ε` is the natural cochain map from the
  augmentation object, placed in degree `0`, to the alternating coface map complex of an augmented
  cosimplicial object. Its degree `0` component is the augmentation. It is the cosimplicial
  counterpart of Mathlib's `AlgebraicTopology.AlternatingFaceMapComplex.ε`.
* `AlgebraicTopology.opFunctorCompAlternatingCofaceMapComplexIso` compares the complex of the
  reversal `CosimplicialObject.opFunctor.obj X` with that of `X`. Reversing the cofaces
  multiplies the degree `n` differential by `(-1) ^ (n + 1)`, so the identity maps need not form
  a cochain map; multiplying by `q n = (-1) ^ (n * (n + 1) / 2)` in degree `n` always does,
  because `q (n + 1) = (-1) ^ (n + 1) * q n`. Since `q 0 = 1`, the comparison is compatible with the
  augmentations (`ε_app_comp_opFunctorCompAlternatingCofaceMapComplexIso_hom_app`).

The comparison is what transports a contraction of the complex of a reversed object to the
original complex. Such a contraction comes, for example, from an extra codegeneracy of the
reversal: maps splitting the last cofaces of the original object, together with a retraction of
its augmentation, that satisfy all the identities of an extra codegeneracy once reversed.
-/

public noncomputable section

open CategoryTheory Category Limits

open scoped Simplicial

universe v u

namespace AlgebraicTopology.AlternatingCofaceMapComplex

/-- The differential of the alternating coface map complex of a cosimplicial object is the
alternating sum `∑ᵢ (-1)ⁱ δⁱ` of the cofaces. -/
theorem obj_d_eq {C : Type*} [Category* C] [Preadditive C] (X : CosimplicialObject C) (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj X).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i :=
  CochainComplex.of_d (fun n ↦ X.obj ⦋n⦌) (objD X) n

end AlgebraicTopology.AlternatingCofaceMapComplex

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The differentials of the alternating coface map complex are the differentials
`AlternatingCofaceMapComplex.objD` of its construction; this is
`AlternatingCofaceMapComplex.obj_d_eq` with the alternating sum of the cofaces kept folded. -/
@[simp]
lemma alternatingCofaceMapComplex_obj_d (X : CosimplicialObject C) (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj X).d n (n + 1) = AlternatingCofaceMapComplex.objD X n :=
  AlternatingCofaceMapComplex.obj_d_eq X n

namespace AlternatingCofaceMapComplex

end AlternatingCofaceMapComplex

end AlgebraicTopology
