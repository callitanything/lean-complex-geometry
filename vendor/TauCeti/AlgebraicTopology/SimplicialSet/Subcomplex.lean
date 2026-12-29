/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialSet/Subcomplex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Subcomplexes transported along isomorphisms, and the empty subcomplex

An isomorphism `e : X ≅ Y` of simplicial sets carries a subcomplex `A` of `X` to the subcomplex
`A.preimage e.inv` of `Y`, and the inclusions of the two subcomplexes are isomorphic arrows. Hence
any class of morphisms that respects isomorphisms, such as the (inner) anodyne extensions, contains
one inclusion exactly when it contains the other. Likewise, two monomorphisms into the same
simplicial set with the same range have isomorphic sources, compatibly with the monomorphisms, and
for monomorphisms `i : A ⟶ B` and `f : B ⟶ Z` the inclusion of the range of `i ≫ f` into the
range of `f` is isomorphic, as an arrow, to `i`.

The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a subfunctor,
so results about subfunctors of type-valued functors apply to subcomplexes.

The empty subcomplex `⊥` has no simplices, so it is not `Nonempty`; for instance, slices and
coslices over a diagram restricted to `⊥` are the whole simplicial set.

## Main results

* `SSet.Subcomplex.isoOfPreimageEq`: for `A.preimage e.inv = B`, the restriction of `e` to an
  isomorphism `(A : SSet) ≅ B`, compatible with the inclusions.
* `SSet.Subcomplex.morphismProperty_ι_iff_of_preimage_eq`: for `A.preimage e.inv = B` and a class
  `W` of morphisms respecting isomorphisms, `W A.ι ↔ W B.ι`.
* `SSet.Subcomplex.isoOfRangeEq`: for monomorphisms `f : X ⟶ Z` and `g : Y ⟶ Z` with the same
  range, the isomorphism `X ≅ Y` through which `f` factors as `g`.
* `SSet.Subcomplex.exists_comp_eq_iff_range_le`: a map factors through a monomorphism `g` exactly
  when its range is contained in that of `g`.
* `SSet.Subcomplex.lift_lift_ι_comp_lift`, `SSet.Subcomplex.lift_ι_comp_homOfLE`: the inclusions
  between subcomplexes contained in each other compose to the identity, also when one of them is an
  iterated subcomplex.
* `SSet.Subcomplex.morphismProperty_iff_homOfLE_of_range_eq`: for monomorphisms `i : A ⟶ B` and
  `f : B ⟶ Z` and a class `W` of morphisms respecting isomorphisms, `W i` holds exactly when `W`
  holds for the inclusion of the range of `i ≫ f` into the range of `f`.
* `SSet.Subcomplex.preimage_eq_subfunctor_preimage`: the preimage of a subcomplex is its preimage
  as a subfunctor.
* `SSet.Subcomplex.not_nonempty_bot`: the empty subcomplex `⊥` is not nonempty.
-/

public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {X Y Z : SSet.{u}}

section

variable (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B)

end

section range

variable (f : X ⟶ Z) (g : Y ⟶ Z) [Mono f] [Mono g] (h : range f = range g)

end range

/-- Let `i : A ⟶ B` and `f : B ⟶ Z` be monomorphisms of simplicial sets, and let `S ≤ T` be the
ranges of `i ≫ f` and of `f`. Then a class of morphisms respecting isomorphisms contains `i`
exactly when it contains the inclusion of `S` into `T`: the two are isomorphic arrows, through
`toRange (i ≫ f)` and `toRange f`. -/
lemma morphismProperty_iff_homOfLE_of_range_eq (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    {A B : SSet.{u}} (i : A ⟶ B) (f : B ⟶ Z) [Mono i] [Mono f] {S T : Z.Subcomplex} (hST : S ≤ T)
    (hS : range (i ≫ f) = S) (hT : range f = T) :
    W i ↔ W (homOfLE hST) := by
  subst hS hT
  refine W.arrow_mk_iso_iff (Arrow.isoMk (asIso (toRange (i ≫ f))) (asIso (toRange f)) ?_)
  rw [← cancel_mono (range f).ι]
  simp

/-- The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a
subfunctor. -/
lemma preimage_eq_subfunctor_preimage (A : X.Subcomplex) (p : Y ⟶ X) :
    A.preimage p = Subfunctor.preimage A p :=
  Subfunctor.ext (funext fun n ↦ by rw [preimage_obj, Subfunctor.preimage_obj])

end SSet.Subcomplex
