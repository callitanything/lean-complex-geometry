/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Category/TopCat/Opens.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts

/-!
# Preimages and images of opens along isomorphisms and inclusions

For an isomorphism `f : X ≅ Y` in `TopCat`, taking preimages along `f.hom` and along `f.inv` are
the two directions of the order isomorphism `Homeomorph.opensCongr` of the homeomorphism
`TopCat.homeoOfIso f`, so the two round trips are the identity on opens. Mathlib records this as
the equivalence of categories `TopologicalSpace.Opens.mapMapIso`; this file records the two
round trips as equalities of opens, the form met when an open of `Y` is compared with the preimage
of its preimage.

The image in `X` of an open subset of an open set `U` lies in `U`. For opens `V ≤ W` of `X`, an
open `Q` of `W` pulled back to `V` along the inclusion and pushed forward to `X` lies in the image
of `Q` in `X`. The inclusion of `V` into `W` is an open embedding,
and an open subset of a Hausdorff space is Hausdorff. A compact subset of `X` lying in an open set
`U` is the image of a compact subset of `U`. For an injective open map `f`, the point `f y` lies in
the image of an open `V` exactly when `y` lies in `V`.

For opens `V ≤ U` of `X`, the opens of `V` can be viewed in the subspace `U` in two ways: by
direct image along the inclusion of `V` into `U`, or through the open `V` of `U`, which is
homeomorphic to `V`. The two descriptions agree, as do the resulting image opens in `X`.

## Main results

* `TopologicalSpace.Opens.map_hom_obj_map_inv_obj`,
  `TopologicalSpace.Opens.map_inv_obj_map_hom_obj`: the preimage along `f.hom` of the preimage
  along `f.inv` of an open is that open, and the other way round.
* `TopologicalSpace.Opens.isOpenEmbedding_obj_le`: the image in `X` of an open of `U` lies in
  `U`.
* `TopologicalSpace.Opens.functor_obj_map_homOfLE_obj_le`: for opens `V ≤ W`, the image in `X`
  of the preimage in `V` of an open of `W` lies in the image of that open.
* `TopologicalSpace.Opens.isOpenEmbedding_toTopCat_map`: the inclusion of `V` into `W` is an open
  embedding.
* `TopologicalSpace.Opens.isOpenMap_functor_obj_inf_compl`: for a closed `S` with trace `T` on
  `U`, the image in `X` of an open `V ∖ T` of `U` is the image of `V` cut down to `X ∖ S`.
* `TopologicalSpace.Opens.exists_compacts_map_inclusion'_eq`: a compact subset of `X` lying in an
  open set `U` is the image of a compact subset of `U` under its inclusion.
* `TopologicalSpace.Opens.inclusionSites`, `TopologicalSpace.Opens.inclusionSitesCompIso`: for
  `V ≤ U`, the opens of `V` viewed in `U`, and the identification of their images in `X`;
  `TopologicalSpace.Opens.coe_inclusionSites_obj` and
  `TopologicalSpace.Opens.mem_inclusionSites_obj` describe the carrier in `U` as the image along
  `Set.inclusion`.
* `TopologicalSpace.Opens.relativeOpen`, `TopologicalSpace.Opens.relativeOpenIso`,
  `TopologicalSpace.Opens.relativeSites`: the open `V` of the subspace `U`, its homeomorphism
  with `V`, and the induced equivalence of opens.
* `TopologicalSpace.Opens.relativeRestrictionSitesIso`,
  `TopologicalSpace.Opens.nestedOpen_image_eq`: the two ways of viewing an open of `V` in `U`,
  and in `X`, agree.
* `IsOpenMap.apply_mem_functor_obj_iff`: for an injective open map `f`, the point `f y` lies in the
  image of an open `V` exactly when `y` lies in `V`.
* `Homeomorph.opensCongr_inverse_refl`, `Homeomorph.opensCongr_inverse_trans`,
  `Homeomorph.opensCongr_inverse_op_trans`: the inverse-opens functors of the order equivalences
  `Homeomorph.opensCongr`, possibly across base universes, satisfy identity and composition laws.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{u}} (f : X ≅ Y)

/-- The image in `X` of an open subset of an open set `U` lies in `U`. -/
@[simp]
theorem isOpenEmbedding_obj_le (U : Opens X) (V : Opens ((toTopCat X).obj U)) :
    U.isOpenEmbedding.functor.obj V ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

/-- The inclusion of an open set `V` into a larger open set `W` is an open embedding. -/
lemma isOpenEmbedding_toTopCat_map {V W : Opens X} (h : V ⟶ W) :
    Topology.IsOpenEmbedding ((toTopCat X).map h) :=
  isOpenEmbedding_of_le h.le

/-- The inclusion of `V` into `W` followed by the inclusion of `W` is the inclusion of `V`. -/
@[reassoc (attr := simp)]
lemma toTopCat_map_comp_inclusion' {V W : Opens X} (h : V ⟶ W) :
    (toTopCat X).map h ≫ inclusion' W = inclusion' V :=
  rfl

/-- A compact subset of `X` lying in an open set `U` is the image of a compact subset of `U`. -/
lemma exists_compacts_map_inclusion'_eq {U : Opens X} {K : Compacts X} (hK : (K : Set X) ⊆ U) :
    ∃ K' : Compacts ((toTopCat X).obj U),
      (K'.map (inclusion' U) (map_continuous _) : Set X) = K := by
  obtain ⟨K', hK'⟩ := (Compacts.range_map U.isOpenEmbedding.isInducing).ge
    (by rwa [set_range_inclusion'])
  exact ⟨K', congrArg SetLike.coe hK'⟩

/-- An open subset of a Hausdorff space is Hausdorff. -/
instance t2Space_toTopCat_obj [T2Space X] (V : Opens X) : T2Space ((toTopCat X).obj V) :=
  inferInstanceAs (T2Space V)

end TopologicalSpace.Opens

/-! ### Nested open subsets -/

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {U V : Opens X}

end TopologicalSpace.Opens

namespace IsOpenMap

end IsOpenMap

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)

end Homeomorph

end
