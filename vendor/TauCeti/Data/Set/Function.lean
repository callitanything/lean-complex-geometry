/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Set/Function.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Sym.Sym2

/-!
# Injectivity on a union, involutions and invariant sets of injective maps

* `Set.InjOn.union_of_disjoint_image`: a map injective on two sets with disjoint images is
  injective on their union.
* `Set.MapsTo.image_eq_of_involutive`: an involution mapping a set into itself maps it onto
  itself.
* `Set.MapsTo.image_inter_eq_preimage_of_involutive`: such an involution carries `s ∩ t` onto
  `s ∩ f ⁻¹' t`.
* `Set.mapsTo_preimage_of_apply_eq`: a map compatible with maps `q` and `q'` to a common type
  carries preimages under `q` into preimages under `q'`.
* `Set.mem_univ_pi_sdiff_update_iff`: membership in `univ.pi A \ univ.pi (Function.update A k B)`.
* `Set.bijOn_preimage_iff`: a map restricts to a bijection from the preimage of `t` onto `t` if
  and only if it is injective on that preimage and `t` is contained in its range.
* `Set.BijOn.preimage_eq_of_injective`: an injective map carrying `s` bijectively onto `t` has
  `f ⁻¹' t = s`.
* `Set.BijOn.insert_exchange`: exchanging a point of the domain of a bijection for another point
  with the same image keeps a bijection.
* `Set.EqOn.eq_of_notMem`: functions that agree on `s` and both vanish off `s` are equal.
* `Set.exists_subset_one_side_of_involutive`: chooses a one-sided section above a set `S ⊆ range f`
  disjoint from the fixed points of an involution `conj`.
* `Set.exists_bijOn_disjoint_image_union_image_eq_preimage`: a map whose fibres are the pairs
  `{x, σ x}`, for a map `σ` without fixed points, has a set of representatives of the pairs over
  each set in its range.
* `Function.involutive_of_forall_apply_eq_iff`: such a map `σ` is an involution.
* `Function.Injective.mapsTo_of_eq_self`: an injective self-map fixing every point outside a
  set `K` maps `K` into itself.
* `Function.Injective.apply_mem_iff_of_eq_self`: such a map preserves membership in every set
  containing `K`.
* `Function.Injective.apply_notMem_pair`: an injective map sends a point other than `b` and `c`
  outside the pair `{f b, f c}`.
* `Function.eq_of_comp_eq_of_eqOn_compl`: two functions agreeing after precomposition with `f`
  and outside `Set.range f` are equal.
* `Function.Injective.extend_mem_of_notMem_image`: extending `f` along an injective map `e`
  with a fallback taking values in `V` outside `Set.range e` lands in `V` off `e '' K` whenever
  `Kᶜ ⊆ f ⁻¹' V`.
* `Function.Injective.val_mem_of_subset_insert`: an injective map into a set `T ⊆ insert z₀ S`
  sends every point other than a preimage of `z₀` into `S`.
* `Function.Injective.eq_of_apply_eq_of_range_inter_subset_singleton`: if `f` is injective,
  `range f ∩ range g ⊆ {z}`, `f x₀ = z`, and `f x = g y`, then `x = x₀`.
-/

public section

namespace Set

variable {α β : Type*} {f : α → β} {s t : Set α}

/-- A map `f` compatible with maps `q` and `q'` to a common type, that is with `q' ∘ f = q`,
carries preimages under `q` into preimages under `q'`. -/
theorem mapsTo_preimage_of_apply_eq {γ : Type*} (f : α → β) {q : α → γ} {q' : β → γ}
    (hf : ∀ x, q' (f x) = q x) (S : Set γ) : MapsTo f (q ⁻¹' S) (q' ⁻¹' S) :=
  fun x hx ↦ by rw [mem_preimage, hf]; exact hx

end Set

open Set

namespace Function

namespace Injective

/-- An injective map fixing every point outside `K` maps `K` into itself. -/
theorem mapsTo_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K : Set α}
    (h : ∀ p ∉ K, f p = p) : MapsTo f K K := by
  have hs : SurjOn f Kᶜ Kᶜ := fun p hp ↦ ⟨p, hp, h p hp⟩
  simpa using hs.mapsTo_compl hf

/-- An injective map fixing every point outside `K` preserves membership in every set `s`
containing `K`. -/
theorem apply_mem_iff_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K s : Set α}
    (h : ∀ p ∉ K, f p = p) (hKs : K ⊆ s) (x : α) : f x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ K
  · exact iff_of_true (hKs (hf.mapsTo_of_eq_self h hx)) (hKs hx)
  · rw [h x hx]

end Function.Injective
