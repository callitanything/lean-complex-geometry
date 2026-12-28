/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/OpenPartialHomeomorph/Continuity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Continuity and punctured neighbourhoods under open partial homeomorphisms

An open partial homeomorphism identifies a neighbourhood of a point of its source with a
neighbourhood of its image. Being injective there, it maps the punctured neighbourhood filter of a
point of its source onto that of the image (`OpenPartialHomeomorph.map_nhdsNE_eq`, with the
one-sided forms `OpenPartialHomeomorph.tendsto_nhdsNE` and
`OpenPartialHomeomorph.tendsto_symm_nhdsNE`). So a point of the source is not isolated
as soon as its image is not (`OpenPartialHomeomorph.nhdsNE_neBot`). For instance, no point in the
source of a chart into a nontrivially normed field is isolated. A function `k` has a limit along
the punctured neighbourhoods of `x` exactly when its representative `k ∘ e.symm` has the same
limit along those of `e x` (`OpenPartialHomeomorph.tendsto_comp_symm_nhdsNE_iff`). Eventual
constancy of a map `f` near `x` is likewise detected by its chart representative
`e' ∘ f ∘ e.symm` near `e x` (`OpenPartialHomeomorph.not_eventuallyConst_comp_symm`).

A function continuous on the target that is constant on the target off a compact subset of it,
read through the open partial homeomorphism on its source and extended by that constant, is
continuous on a Hausdorff domain (`OpenPartialHomeomorph.continuous_ite_source_of_eq_off_compact`).
This transplants a compactly supported function on a chart to the whole space.

For `u` continuous on `s` and a map `g` continuous on `t`, the coordinate expression
`g ∘ u ∘ e.symm` is continuous on the part `e.target ∩ e.symm ⁻¹' (s ∩ u ⁻¹' t)` of the target
(`OpenPartialHomeomorph.continuousOn_comp_comp_symm`), which is open when `s` and `t` are
(`OpenPartialHomeomorph.isOpen_inter_preimage_symm_inter_preimage`).
-/

public section

open Filter Set Topology

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open partial homeomorphism sends the punctured neighbourhoods of a point of its source to
the punctured neighbourhoods of its image. -/
theorem tendsto_nhdsNE (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, e.eventually_ne_nhdsWithin hx⟩

/-- The inverse of an open partial homeomorphism sends the punctured neighbourhoods of the image of
a point of its source to the punctured neighbourhoods of that point. -/
theorem tendsto_symm_nhdsNE (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
  simpa only [e.left_inv hx] using e.symm.tendsto_nhdsNE (e.map_source hx)

/-- An open partial homeomorphism maps the punctured neighbourhood filter of a point of its source
onto the punctured neighbourhood filter of its image. This is the analogue of Mathlib's
`Homeomorph.map_punctured_nhds_eq`. -/
@[simp]
theorem map_nhdsNE_eq (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    map e (𝓝[≠] x) = 𝓝[≠] (e x) :=
  -- The proof follows Mathlib's `OpenPartialHomeomorph.map_nhds_eq`, with `tendsto_nhdsNE` in
  -- place of continuity.
  le_antisymm (e.tendsto_nhdsNE hx) <|
    le_map_of_right_inverse
      (eventually_nhdsWithin_of_eventually_nhds (e.eventually_right_inverse' hx))
      (e.tendsto_symm_nhdsNE hx)

/-- A point of the source of an open partial homeomorphism is not isolated if its image is not. -/
theorem nhdsNE_neBot (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    [(𝓝[≠] (e x)).NeBot] : (𝓝[≠] x).NeBot := by
  rw [← map_neBot_iff e, e.map_nhdsNE_eq hx]
  infer_instance

/-- A function `k` tends to `l` along the punctured neighbourhoods of a point `x` of the source of
`e` exactly when its representative `k ∘ e.symm` does along the punctured neighbourhoods of
`e x`. -/
theorem tendsto_comp_symm_nhdsNE_iff (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    {α : Type*} {k : X → α} {l : Filter α} :
    Tendsto (k ∘ e.symm) (𝓝[≠] (e x)) l ↔ Tendsto k (𝓝[≠] x) l := by
  rw [← e.map_nhdsNE_eq hx, tendsto_map'_iff]
  exact tendsto_congr' <| ((e.eventually_left_inverse hx).filter_mono nhdsWithin_le_nhds).mono
    fun y hy ↦ congrArg k hy

/-- If `f` is not eventually constant near `x`, then its chart representative `e' ∘ f ∘ e.symm`
is not eventually constant near `e x`, provided `f ∘ e.symm` maps a neighbourhood of `e x` into
the source of `e'`. -/
theorem not_eventuallyConst_comp_symm {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Y} {x : X} (e : OpenPartialHomeomorph X Z) {e' : OpenPartialHomeomorph Y W}
    (hx : x ∈ e.source)
    (hZ2 : ∀ᶠ z in 𝓝 (e x), f (e.symm z) ∈ e'.source)
    (hne : ¬ EventuallyConst f (𝓝 x)) :
    ¬ EventuallyConst (fun z ↦ e' (f (e.symm z))) (𝓝 (e x)) := fun h ↦ by
  refine hne (((h.comp_tendsto (e.continuousAt hx)).comp e'.symm).congr ?_)
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).tendsto.eventually hZ2] with y hy hy'
  rw [e.left_inv hy] at hy'
  simp only [Function.comp_apply, e.left_inv hy, e'.left_inv hy']

end OpenPartialHomeomorph
