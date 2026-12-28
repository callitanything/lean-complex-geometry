/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/FiberBundle/Trivialization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Preferred trivializations and disjoint unions of trivializations

Near a point `v₀` of the total space of a fibre bundle, every point lies over the base set of the
preferred trivialization at the base point `v₀.proj`, so it can be read in that trivialization;
likewise near a point `b` of the base, every point lies in the base set of the preferred
trivialization at `b`.
A compact subset of the total space lies over finitely many preferred trivializing base sets.
An arbitrary family of trivializations over pairwise disjoint open base sets glues to one
trivialization over their union, with the same forward and inverse maps on each constituent.
The coordinate change between two trivializations is jointly continuous in the base point and the
fibre coordinate over the overlap of their base sets, which makes the transition functions of a
fibre bundle continuous.
A homeomorphism of the total space with a product, lying over the base, is a trivialization over
the whole base.
A map is continuous as soon as every point of the base lies in the base set of a trivialization,
and the trivializations at the points of the base of a fibre bundle make its projection such a
locally trivial map.
Finally, the inverse of a trivialization undoes a coordinate change into it, and over a point
of its base set a trivialization is an equivalence between the fibre and the model fibre.
When the model fibre is a point, so is every fibre, and a projection with a chosen point in each
fibre is a bijection onto the base.

## Main results

* `Bundle.TotalSpace.eventually_proj_mem_baseSet_trivializationAt`: near `v₀`, points lie over
  the base set of the trivialization at `v₀.proj`.
* `FiberBundle.eventually_mem_baseSet_trivializationAt`: near a base point `b`, points lie in the
  base set of the trivialization at `b`.
* `IsCompact.exists_finset_subset_preimage_biUnion_baseSet`: a compact subset of the total
  space lies over a finite union of preferred trivializing base sets.
* `TauCeti.continuous_of_forall_exists_trivialization`: a locally trivial map is continuous.
* `Homeomorph.toTrivialization`: a homeomorphism `Z ≃ₜ B × F` over `B` is a trivialization of the
  projection `Z → B` over all of `B`.
* `FiberBundle.continuous_of_forall_trivialization`: chart formulas continuous at each point give
  continuity of a map of total spaces over the identity.
* `FiberBundle.exists_trivialization_mem_baseSet`: the projection of a fibre bundle is locally
  trivial.
* `Bundle.Trivialization.continuousOn_coordChange`: coordinate changes are jointly continuous over
  the overlap of the base sets.
* `Bundle.Trivialization.isOpen_preimage`: the preimage under `proj` of an open subset of
  `e.baseSet` is open.
* `Bundle.Trivialization.eq_of_apply_eq`: a trivialization is injective over its base set.
* `Bundle.Trivialization.eq_of_proj_eq_of_snd_eq`: two points over the base set with the same
  projection and fibre coordinate are equal.
* `Bundle.Trivialization.coe_restrOpen`, `Bundle.Trivialization.coe_restrOpen_symm`,
  `Bundle.Trivialization.restrOpen_baseSet`: the restriction of a trivialization to an open set of
  the base keeps its forward and inverse maps and intersects its base set with that set.
* `Bundle.Trivialization.transFiberHomeomorph_baseSet`,
  `Bundle.Trivialization.transFiberHomeomorph_symm_apply`: changing the fibre of a trivialization
  along a homeomorphism `h` keeps its base set, and its inverse applies `h.symm` to the fibre
  coordinate first.
* `Bundle.Trivialization.op_smul_symm`, `Bundle.Trivialization.op_smul_symm_one`,
  `Bundle.Trivialization.op_snd_smul_symm_one`, and `Bundle.Trivialization.op_inv_mul_smul`: for a
  right-equivariant trivialization, the inverse turns right multiplication into the right action,
  recovers points over `e.baseSet` from the unit section, and transports points in the same fibre.
* `Bundle.Trivialization.symm_mk_coordChange`: the inverse of `e₂` undoes the coordinate change
  from `e₁` to `e₂`, landing on the point with the original fibre coordinate in `e₁`.
* `Bundle.Trivialization.equivAt`: a trivialization as an equivalence between the fibre over a
  point of its base set and the model fibre.
* `Bundle.Trivialization.isOpen_sheet`: for a trivialization with discrete fibre of a map,
  the sheet of a given index over an open subset of the base set is open.
* `Bundle.Trivialization.map_mem_sheet_iff`, `Bundle.Trivialization.map_symm_eq_of_mem_sheet`:
  a continuous map `g` over the base, between two trivialized maps with discrete target fibre,
  carries the sheets of `p` over a preconnected set onto sheets of `q`.
* `TauCeti.nonempty_fiber_of_nonempty`: a bundle with nonempty model fibre has nonempty fibres.
* `Bundle.Trivialization.compHomeomorphOfEq`: pre-composing a trivialization with a homeomorphism
  intertwining two projections.
* `TauCeti.subsingleton_fiber_of_subsingleton`, `TauCeti.bijective_proj_of_subsingleton`: a fibre
  bundle whose model fibre is a point has point fibres, and with a chosen point in each fibre its
  projection is a bijection.
-/

public section

open Bundle Filter Set
open scoped Topology

namespace Bundle.TotalSpace

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

end Bundle.TotalSpace

namespace Bundle.Trivialization

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B}

/-- The coordinate change `(b, v) ↦ e₁.coordChange e₂ b v` between two trivializations is jointly
continuous over the overlap of their base sets. -/
theorem continuousOn_coordChange (e₁ e₂ : Trivialization F proj) :
    ContinuousOn (fun p : B × F ↦ e₁.coordChange e₂ p.1 p.2)
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) := by
  -- Over the overlap, the coordinate change is the second coordinate of `e₂ ∘ e₁⁻¹`.
  have hsymm : ContinuousOn e₁.toOpenPartialHomeomorph.symm
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :=
    e₁.toOpenPartialHomeomorph.continuousOn_symm.mono fun _ hp ↦ e₁.mem_target.2 hp.1.1
  have hmaps : MapsTo e₁.toOpenPartialHomeomorph.symm ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ)
      e₂.toOpenPartialHomeomorph.source := fun _ hp ↦
    e₂.mem_source.2 (by rw [e₁.proj_symm_apply' hp.1.1]; exact hp.1.2)
  refine (continuous_snd.comp_continuousOn
    (e₂.toOpenPartialHomeomorph.continuousOn.comp hsymm hmaps)).congr
    fun p hp ↦ ?_
  simp only [Function.comp_apply, e₂.coe_coe, ← e₁.mk_coordChange e₂ hp.1.1 hp.1.2 p.2]

section Equivariant

open MulOpposite

end Equivariant

end Bundle.Trivialization

namespace TauCeti

end TauCeti

namespace Homeomorph

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B} (h : Z ≃ₜ B × F) (hproj : ∀ z, (h z).1 = proj z)

end Homeomorph

namespace FiberBundle

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- A map of total spaces over the identity is continuous if, near each point, source and target
trivializations express it by a coordinate formula continuous at that point. Neither total space
needs a pre-existing fibre-bundle instance or topological structures on its individual fibres. -/
theorem continuous_of_forall_trivialization {F₁ F₂ : Type*} [TopologicalSpace F₁]
    [TopologicalSpace F₂] {E₁ E₂ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)]
    (Φ : TotalSpace F₁ E₁ → TotalSpace F₂ E₂) (hΦ : ∀ p, (Φ p).proj = p.proj)
    (h : ∀ p : TotalSpace F₁ E₁, ∃ (e₁ : Trivialization F₁ (π F₁ E₁))
      (e₂ : Trivialization F₂ (π F₂ E₂)) (ψ : B → F₁ → F₂),
      p.proj ∈ e₁.baseSet ∧ p.proj ∈ e₂.baseSet ∧
      ContinuousAt (fun q ↦ ψ q.proj (e₁ q).2) p ∧
      ∀ q, q.proj ∈ e₁.baseSet → q.proj ∈ e₂.baseSet →
        (e₂ (Φ q)).2 = ψ q.proj (e₁ q).2) :
    Continuous Φ := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨e₁, e₂, ψ, hp₁, hp₂, hψ, heq⟩ := h p
  have hπ : ContinuousAt (π F₁ E₁) p := e₁.continuousAt_proj (e₁.mem_source.2 hp₁)
  have hev : (fun q ↦ (e₂ (Φ q)).2) =ᶠ[𝓝 p] fun q ↦ ψ q.proj (e₁ q).2 := by
    filter_upwards [e₁.open_source.mem_nhds (e₁.mem_source.2 hp₁),
      hπ.preimage_mem_nhds (e₂.open_baseSet.mem_nhds hp₂)] with q hq hq'
    exact heq q (e₁.mem_source.1 hq) hq'
  refine (e₂.tendsto_nhds_iff (e₂.mem_source.2 (by rw [hΦ]; exact hp₂))).2
    ⟨?_, (hψ.congr_of_eventuallyEq hev).tendsto⟩
  simpa only [Function.comp_def, hΦ] using hπ.tendsto

end FiberBundle

/-- A compact subset of a fibre bundle's total space lies over a finite union of the
chosen trivializing base sets. -/
theorem IsCompact.exists_finset_subset_preimage_biUnion_baseSet
    {B : Type*} [TopologicalSpace B] {F : Type*} [TopologicalSpace F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {K : Set (TotalSpace F E)} (hK : IsCompact K) :
    ∃ s : Finset B, K ⊆ π F E ⁻¹' ⋃ b ∈ s, (trivializationAt F E b).baseSet := by
  obtain ⟨s, hs⟩ := (hK.image (FiberBundle.continuous_proj F E)).elim_finite_subcover
    (fun b : B ↦ (trivializationAt F E b).baseSet)
    (fun b ↦ (trivializationAt F E b).open_baseSet)
    (fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt F E b⟩)
  exact ⟨s, fun p hp ↦ hs (mem_image_of_mem _ hp)⟩

namespace Bundle.Trivialization

section DisjointUnion

variable {ι B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [Nonempty F] [∀ b, Nonempty (E b)]
  (e : ι → Trivialization F (π F E))
  (hd : Pairwise fun i j ↦ Disjoint (e i).baseSet (e j).baseSet)

end DisjointUnion

section CoordChange

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, Nonempty (E x)]

end CoordChange

end Bundle.Trivialization

namespace Bundle.Trivialization

section SheetComparison

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X} {g : E → F}

end SheetComparison

end Bundle.Trivialization

namespace TauCeti

section Subsingleton

variable {B : Type*} [TopologicalSpace B] (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

end Subsingleton

end TauCeti
