/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Flasque/Locality.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Order.Zorn
public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Flasqueness is a local property

A sheaf of sets is flasque when all of its restriction maps are surjective. This file proves that
this can be checked locally: if every point of `X` has an open neighbourhood `W` such that every
restriction map `F(V) → F(U)` with `U ⊆ V ⊆ W` is surjective, then every restriction map of `F`
is surjective.

The proof is the classical Zorn argument. Fix `U ⊆ V` and a section `s` over `U`, and order the
extensions of `s` to opens between `U` and `V` by extension of domain. A chain of extensions glues
to an upper bound, so there is a maximal extension `t` over some `O`. Given a point `x ∈ V`, choose
a neighbourhood `W` as above; the restriction of `t` to `O ∩ V ∩ W` extends to `V ∩ W` because
restrictions inside `W` are surjective, and the two sections glue to an extension over
`O ∪ (V ∩ W)`. Maximality forces `x ∈ O`, hence `O = V`.

The argument is carried out for presheaves of types satisfying the sheaf condition, and is then
transported to sheaves valued in a concrete category whose forgetful functor preserves limits, such
as sheaves of modules or of abelian groups. For such sheaves Mathlib's `TopCat.Sheaf.IsFlasque`
asks that all restriction maps be epimorphisms; surjective restrictions are epimorphisms, so the
locality statement yields flasqueness. If the forgetful functor moreover preserves epimorphisms,
flasqueness is shown to be equivalent to flasqueness of the restrictions to the members of some
open cover; since flasqueness is invariant under isomorphism, a sheaf which is locally isomorphic
to flasque sheaves is then flasque.

## Main declarations

* `TopCat.Presheaf.IsFlasque.of_iso`: a presheaf isomorphic to a flasque presheaf is flasque;
* `TopCat.Presheaf.IsSheaf.map_surjective_of_locally_flasque`: the locality statement for
  sheaves of types;
* `TopCat.Sheaf.map_surjective_of_locally_flasque`: the same statement for sheaves valued in a
  concrete category;
* `TopCat.Sheaf.isFlasque_of_locally_flasque`: local surjectivity of restrictions implies
  flasqueness;
* `TopCat.Sheaf.isFlasque_iff_locally_isFlasque`: a sheaf is flasque if and only if every point
  has an open neighbourhood on which its restriction is flasque;
* `TopCat.Sheaf.isFlasque_of_locally_iso`: a sheaf which is locally isomorphic to flasque sheaves
  is flasque.
* `CategoryTheory.Sheaf.isFlasque`: flasque sheaves, as a class of objects closed under
  isomorphisms.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Chapitre II, §3.
* G. E. Bredon, *Sheaf Theory*, Chapter II, §5.
-/

public section

universe u w

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace TopCat

variable {X : TopCat.{u}}

namespace Presheaf

/-- A presheaf isomorphic to a flasque presheaf is flasque. -/
theorem IsFlasque.of_iso {C : Type*} [Category* C] {F G : Presheaf C X} (e : F ≅ G)
    [F.IsFlasque] : G.IsFlasque where
  epi {U V} i := by
    have : G.map i = e.inv.app U ≫ F.map i ≫ e.hom.app V := by simp
    rw [this]
    infer_instance

end Presheaf

namespace Sheaf

section Locality

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]

end Locality

section Restriction

variable {C : Type*} [Category.{u} C]

end Restriction

end Sheaf

end TopCat

namespace CategoryTheory.Sheaf

/-- Flasque sheaves on `X` with values in `A`, as a class of objects. -/
def isFlasque (X : TopCat.{u}) (A : Type*) [Category* A] :
    ObjectProperty (Sheaf (Opens.grothendieckTopology X) A) :=
  fun G ↦ TopCat.Presheaf.IsFlasque G.obj

/-- A sheaf satisfies `isFlasque` exactly when its underlying presheaf is flasque. -/
@[simp]
lemma isFlasque_iff {X : TopCat.{u}} {A : Type*} [Category* A]
    {G : Sheaf (Opens.grothendieckTopology X) A} :
    isFlasque X A G ↔ TopCat.Presheaf.IsFlasque G.obj :=
  Iff.rfl

/-- A sheaf isomorphic to a flasque sheaf is flasque. -/
instance {X : TopCat.{u}} {A : Type*} [Category* A] :
    (isFlasque X A).IsClosedUnderIsomorphisms where
  of_iso e h := @TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ ((sheafToPresheaf _ _).mapIso e) h

end CategoryTheory.Sheaf
