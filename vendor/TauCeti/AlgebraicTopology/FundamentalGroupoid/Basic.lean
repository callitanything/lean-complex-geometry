/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/FundamentalGroupoid/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.IsConnected

/-!
# Basic results on fundamental groupoids

This file records basic facts about fundamental groupoids: over a path-connected space every pair
of objects is joined by a morphism so the fundamental groupoid is connected as a category, and
when comparing the fundamental groupoid of a space with those of its subspaces, the functor
induced by a continuous map is injective on objects exactly when the map is injective (as
`CategoryTheory.Subgroupoid.im` requires), membership of a path class in a subgroupoid is
unchanged by transporting its endpoints along equalities, a path that stays at its start has the
class of an identity, paths that agree at every time have the same class, and the induced functor
of a composite acts on a single morphism as the composite of the induced functors. The inverse of
the class of a path is the class of the reversed path, and following the class of a path by an
`eqToHom` is the class of the cast path.

## Main declarations

* `FundamentalGroupoid.nonempty_hom`, `FundamentalGroupoid.instIsConnected`: the fundamental
  groupoid of a path-connected space has nonempty hom-sets and is connected as a category.
* `ContinuousMap.fundamentalGroupoid_map_obj_injective_iff`: the functor of fundamental groupoids
  induced by a continuous map is injective on objects if and only if the map is injective.
* `Path.Homotopic.Quotient.cast_mem_arrows_iff`: membership of a path class in a
  subgroupoid of the fundamental groupoid is unchanged by casting its endpoints along equalities.
* `Path.Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq`: a path that stays at its start has
  the class of an identity, read along the equality of its endpoints.
* `Path.Homotopic.Quotient.eqToHom_comp_mk_eq_mk_of_forall_apply_eq`: two paths that agree at
  every time have the same class, read along the equality of their starting points.
* `FundamentalGroupoid.map_comp_map`: the morphism-level form of `FundamentalGroupoid.map_comp`.
* `FundamentalGroupoid.fromPath_naturality_eqToHom`: naturality of `fromPath` up to `eqToHom`
  along a continuous map carrying one path to another.
* `FundamentalGroupoid.inv_fromPath_mk`, `FundamentalGroupoid.fromPath_mk_comp_eqToHom`: the
  inverse of the class of a path, and the class of a path followed by an `eqToHom`, are classes
  of the reversed and of the cast path.
* `FundamentalGroupoidFunctor.homotopicMapsNatIso_app`: the component at `x` of the natural
  isomorphism induced by a homotopy is the class of its trace at `x`.
-/

public section

open CategoryTheory

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Path.Homotopic.Quotient

/-- Membership of a path class in a subgroupoid of the fundamental groupoid is unchanged by
casting its endpoints along equalities. -/
@[simp]
theorem cast_mem_arrows_iff {S : Subgroupoid (FundamentalGroupoid X)} {a b a' b' : X}
    (q : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b) :
    (q.cast (x' := a') (y' := b') ha hb : FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b') ∈
        S.arrows (FundamentalGroupoid.mk a') (FundamentalGroupoid.mk b') ↔
      (q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ∈
        S.arrows (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b) := by
  subst ha hb
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

end Path.Homotopic.Quotient

namespace FundamentalGroupoid

end FundamentalGroupoid

namespace ContinuousMap

/-- The functor between fundamental groupoids induced by a continuous map is injective on objects
if and only if the map is injective. -/
@[simp]
theorem fundamentalGroupoid_map_obj_injective_iff (f : C(X, Y)) :
    Function.Injective (FundamentalGroupoid.map f).obj ↔ Function.Injective f := by
  -- On objects, `map f` is `f` conjugated by the equivalence `FundamentalGroupoid.equiv`.
  have h : (FundamentalGroupoid.map f).obj =
      (FundamentalGroupoid.equiv Y).symm ∘ f ∘ FundamentalGroupoid.equiv X := by
    ext x
    simp
  rw [h, EquivLike.comp_injective, EquivLike.injective_comp]

end ContinuousMap
