/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Logic/Equiv/PartialEquiv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Image transport, intertwining and plaques for partial equivalences

This file supplements `PartialEquiv.image_source_inter_eq'` and `PartialEquiv.image_trans_source` in
`Mathlib.Logic.Equiv.PartialEquiv` with equational formulas for source-restricted images under
compositions `e.trans e'`, source restrictions `e.restr u`, and coordinate transitions
`e.symm.trans e'` (with or without restriction to a subset `u` of the intermediate space). It also
shows that if `e` intertwines a self-map of its source with a map `A`, then `e.symm` intertwines
them in the other direction, and that two partial equivalences which agree on a subset of both
sources differ there by their comparison `e₂⁻¹ ∘ e₁`, which fixes that subset pointwise. Finally,
it defines the plaques of a partial equivalence into a product: the slices of its source on which
the second coordinate is constant.

## Main declarations

* `PartialEquiv.image_trans_source_inter`: `(e.trans e') '' ((e.trans e').source ∩ s) =
  e' '' (e'.source ∩ e '' (e.source ∩ s))`.
* `PartialEquiv.image_restr_source_inter`: `(e.restr u) '' ((e.restr u).source ∩ s) =
  (e.restr u).target ∩ e '' (e.source ∩ s)`.
* `PartialEquiv.image_symm_trans_source_inter` and
  `PartialEquiv.image_restr_symm_trans_source_inter`: transport of `e '' (e.source ∩ s)` onto
  `e' '' (e'.source ∩ s)` intersected with the transition target.
* `PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`: a point of the source of a
  transition `e.symm.trans e'` lies in the target of `e`, and `e.symm` sends it into the source of
  `e'`; a converse of `PartialEquiv.mem_symm_trans_source`.
* `PartialEquiv.preimage_eq_iUnion_symm_image`: if every point of `f ⁻¹' P` lies in the source of
  one of a family of partial equivalences `e x`, the preimage is the union of the images under
  `(e x).symm` of the sets of coordinates which `f ∘ (e x).symm` carries into `P`.
* `PartialEquiv.preimage_singleton_inter_symm_image_eq_singleton`: the fibre of `f` over `f x`
  inside `e.symm '' s` is `{x}` when `e x` is the only point of `s` that `f ∘ e.symm` carries to
  `f x`.
* `PartialEquiv.symm_map_of_intertwines`: if `e` intertwines a self-map `f` of its source with a
  map `A`, then `A` preserves the target and `e.symm` intertwines `A` with `f`.
* `PartialEquiv.subset_trans_symm_source`, `PartialEquiv.trans_symm_apply_eq_self` and
  `PartialEquiv.apply_trans_symm_apply`: if `e₁` and `e₂` agree on a subset `S` of both sources,
  the comparison `θ = e₂⁻¹ ∘ e₁` is defined on `S`, fixes its points, and satisfies `e₂ ∘ θ = e₁`
  on its whole source.
* `PartialEquiv.plaque`: the plaque of `φ : PartialEquiv α (β × γ)` at `v`, the points of the
  source of `φ` whose second coordinate is `v`, with `PartialEquiv.mem_plaque`,
  `PartialEquiv.pairwise_disjoint_plaque`, `PartialEquiv.iUnion_plaque` (plaques partition the
  source), `PartialEquiv.plaque_eq_of_target_eq_prod` (slices of a product target) and
  `PartialEquiv.image_plaque`.
-/

public section

namespace PartialEquiv

variable {α β γ : Type*}

/-- If `e x` lies in a set `s` of coordinates and is the only point of `s` that `f ∘ e.symm`
carries to `f x`, then the fibre of `f` over `f x` inside `e.symm '' s` is `{x}`. -/
theorem preimage_singleton_inter_symm_image_eq_singleton {δ : Type*} {f : α → δ} {x : α}
    (e : PartialEquiv α β) (hx : x ∈ e.source) {s : Set β} (hxs : e x ∈ s)
    (hisol : ∀ z ∈ s, z ≠ e x → f (e.symm z) ≠ f x) :
    f ⁻¹' {f x} ∩ e.symm '' s = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, e x, hxs, e.left_inv hx⟩, ?_⟩
  rintro _ ⟨hz, z, hzs, rfl⟩
  rw [not_imp_not.1 (hisol z hzs) hz, e.left_inv hx]

/-! ### Comparing two partial equivalences which agree at a point -/

section Comparison

variable {e₁ e₂ : PartialEquiv α β} {x : α}

end Comparison

/-! ### Plaques of a partial equivalence into a product -/

section Plaque

open Set

variable {φ : PartialEquiv α (β × γ)}

end Plaque

end PartialEquiv
