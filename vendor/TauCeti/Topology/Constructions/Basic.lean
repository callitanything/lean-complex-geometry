/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Constructions/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.SeparatedMap
import TauCeti.Data.Set.Prod

/-!
# Quotients by setoids, fibre products, and subtypes of topological spaces

This file adds to Mathlib's quotient-topology API for `Quotient.mk s`, where `s : Setoid X`, to
the topology of the fibre product `Function.Pullback f g`, a subspace of the product, and to the
subtype-topology convergence API for continuous maps on subtypes.

## Main results

* `Setoid.image_quotient_mk_compl`: if `s` identifies only points of `t`, the quotient map sends
  the complement of `t` onto the complement of the image of `t`.
* `Setoid.isOpen_image_quotient_mk`: the image of an open set closed under `s` is open.
* `Setoid.isOpenEmbedding_domRestrict_quotient_mk_of_isOpen`: the quotient map restricted to an
  open set whose points are related only to themselves is an open embedding.
* `Setoid.isClosedMap_quotient_mk_of_isClosed`: on a compact space, the quotient map by a relation
  that is closed in `X × X` is a closed map.
* `Function.Pullback.continuous_fst`, `Function.Pullback.continuous_snd`: the projections of the
  fibre product are continuous.
* `Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp`: open maps are stable under
  pullback; the projection of a fibre product to one factor is open onto its range when the map
  from the other factor is.
* `Function.Pullback.isEmbedding_fst`, `Function.Pullback.isEmbedding_snd`: embeddings are stable
  under pullback; the projection of a fibre product to one factor is an embedding when the map
  from the other factor is.
* `ContinuousMap.pullbackFst`, `ContinuousMap.pullbackSnd`, `ContinuousMap.mapPullback`,
  `ContinuousMap.mapPullbackSnd`, `Homeomorph.pullbackComm`: bundled projections, functoriality,
  and symmetry of the fibre product.
* `Homeomorph.pullbackId`: the fibre product of a continuous map `φ : X → Y` with the identity of
  `Y` is `X`.
* `ContinuousMap.mapPullbackFst`: the map `X₁ ×_Y Z → X₂ ×_Y Z`, `(x, z) ↦ (g x, z)`, induced
  by a map `g` of first factors over `Y`, the first-factor counterpart of
  `ContinuousMap.mapPullbackSnd`.
* `ContinuousMap.range_mapPullbackFst`, `ContinuousMap.isOpenEmbedding_mapPullbackFst`: its image
  is the part over the image of `g`, and it is an open embedding when `g` is one, as for the
  pullback over an open part of the parameters into the pullback over all of them.
* `ContinuousAt.tendsto_comap_val`, `Continuous.tendsto_comap_val`: a continuous function on a
  subtype tends to `f x` along `Filter.comap Subtype.val (𝓝 x.val)`.
* `Topology.IsQuotientMap.of_comp_eq_comp`: quotient maps are stable under pullback along a
  continuous injection when the pulled-back inclusion is a closed map, as for the restriction of a
  quotient map to the preimage of a closed set.
* `IsOpenMap.of_comp_eq_comp`: open maps are stable under pullback along a continuous injection
  when the pulled-back inclusion is inducing, as for the restriction of an open map to the
  preimage of any set.
* `TauCeti.induced_eq_induced_of_tendsto_iff`: two induced topologies agree when
  convergence of filters to points agrees.
-/

public section

open Set Topology

namespace Setoid

variable {X : Type*} (s : Setoid X)

variable [TopologicalSpace X]

end Setoid

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Y} {g : Z → Y}

/-- The projection `X ×_Y Z → X` is continuous. -/
@[fun_prop]
theorem Function.Pullback.continuous_fst : Continuous (Pullback.fst : f.Pullback g → X) :=
  _root_.continuous_fst.comp continuous_subtypeVal

/-- The projection `X ×_Y Z → Z` is continuous. -/
@[fun_prop]
theorem Function.Pullback.continuous_snd : Continuous (Pullback.snd : f.Pullback g → Z) :=
  _root_.continuous_snd.comp continuous_subtypeVal

/-- **Open maps are stable under pullback.** Let `f : X → Y` be open onto its range and
`g : Z → Y` continuous, and let `ι : P → X × Z` induce the topology of `P` and have image the
fibre product `{p | f p.1 = g p.2}`, as the inclusion of `Function.Pullback f g` does. Then the
projection `P → Z` is open onto its range.

Near each of its points, an open subset of `P` contains the part of `P` over a box `U ×ˢ V`. The
projection of that part is the part of the range lying in `V ∩ g ⁻¹' O`, where `O` is an open set
cutting `f '' U` out of the range of `f`. -/
theorem Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp [TopologicalSpace Y]
    {P : Type*} [TopologicalSpace P] {ι : P → X × Z} (hι : IsInducing ι)
    (hrange : range ι = {p | f p.1 = g p.2}) (hf : IsOpenMap (rangeFactorization f))
    (hg : Continuous g) : IsOpenMap (rangeFactorization (Prod.snd ∘ ι)) := by
  have hfg (q : P) : f (ι q).1 = g (ι q).2 := hrange.subset (mem_range_self q)
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨T, hT, rfl⟩ := hι.isOpen_iff.1 hW
  obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := isOpen_prod_iff.1 hT _ _ hw
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hf U hU)
  have hfU : f '' U = O ∩ range f := by
    simpa only [image_image, subtypeVal_rangeFactorization, image_preimage_eq_inter_range,
      Subtype.range_coe] using (congrArg (Subtype.val '' ·) hOU).symm
  refine Filter.mem_of_superset ((hV.inter (hO.preimage hg)).preimage continuous_subtypeVal
    |>.mem_nhds ⟨hwV, ?_⟩) ?_
  · simpa [hfg w] using (hfU.subset (mem_image_of_mem f hwU)).1
  · rintro ⟨_, q, rfl⟩ ⟨hqV, hqO⟩
    obtain ⟨x, hxU, hx⟩ : g (ι q).2 ∈ f '' U := hfU ▸ ⟨hqO, (ι q).1, hfg q⟩
    obtain ⟨q', hq'⟩ : (x, (ι q).2) ∈ range ι := hrange ▸ hx
    exact ⟨q', show ι q' ∈ T from hq' ▸ hUV ⟨hxU, hqV⟩, Subtype.ext (by simp [hq'])⟩

variable (f g)

/-- The projection `X ×_Y Z → X`, bundled as a continuous map. -/
def ContinuousMap.pullbackFst : C(f.Pullback g, X) :=
  ⟨Function.Pullback.fst, Function.Pullback.continuous_fst⟩

/-- The projection `X ×_Y Z → Z`, bundled as a continuous map. -/
def ContinuousMap.pullbackSnd : C(f.Pullback g, Z) :=
  ⟨Function.Pullback.snd, Function.Pullback.continuous_snd⟩

@[simp] theorem ContinuousMap.coe_pullbackFst : ⇑(pullbackFst f g) = Function.Pullback.fst := (rfl)

@[simp] theorem ContinuousMap.coe_pullbackSnd : ⇑(pullbackSnd f g) = Function.Pullback.snd := (rfl)

section MapPullback

variable {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
  [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {f₁ : X₁ → Y₁} {g₁ : Z₁ → Y₁} {f₂ : X₂ → Y₂} {g₂ : Z₂ → Y₂}
  (mapX : C(X₁, X₂)) (mapY : Y₁ → Y₂) (mapZ : C(Z₁, Z₂))
  (commX : f₂ ∘ ⇑mapX = mapY ∘ f₁) (commZ : g₂ ∘ ⇑mapZ = mapY ∘ g₁)

end MapPullback

section MapPullbackSnd

variable {X Y Z₁ Z₂ : Type*}
  [TopologicalSpace X] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  (f : X → Y) {p : Z₁ → Y} {q : Z₂ → Y} (g : C(Z₁, Z₂)) (hg : q ∘ ⇑g = p)

end MapPullbackSnd

section MapPullbackFst

variable {X₁ X₂ Y Z : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z]
  {p : X₁ → Y} {q : X₂ → Y} (g : C(X₁, X₂)) (hg : q ∘ ⇑g = p) (f : Z → Y)

end MapPullbackFst

end Pullback

section Subtype

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Prop} {f : Subtype p → Y}

end Subtype

namespace TauCeti

end TauCeti
