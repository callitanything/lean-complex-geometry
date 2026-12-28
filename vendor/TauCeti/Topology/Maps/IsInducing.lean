/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Maps/IsInducing.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Sets.Opens

/-!
# Reading neighbourhoods, limits and inverses through an inducing restriction

If the restriction of a map `f` to a set `K` is inducing, then at every point `x ∈ K` the
within-neighbourhood filter `𝓝[K] x` is the pullback `comap f (𝓝 (f x)) ⊓ 𝓟 K`
(`Topology.IsInducing.nhdsWithin_eq_comap_inf_principal_of_domRestrict`), generalizing
`OpenPartialHomeomorph.nhds_eq_comap_inf_principal` to arbitrary subsets without openness. Hence
within-neighbourhoods of `x ∈ K` (`Topology.IsInducing.mem_nhdsWithin_iff_of_domRestrict`,
`Topology.IsInducing.exists_mem_nhds_inter_preimage_subset`) and convergence to `𝓝[K] x` or `𝓝 x`
for families eventually in `K` (`Topology.IsInducing.tendsto_nhdsWithin_iff_of_domRestrict`,
`Topology.IsInducing.tendsto_nhds_iff_of_domRestrict`,
`Topology.IsInducing.tendsto_nhds_of_tendsto_comp`) can be read through `f`. So can limits of maps:
let the values at each point of a set `Ω` of maps `x i`
eventually lie in `K` along a nontrivial filter. A limit `g`, continuous on `Ω` and with values in
`f '' K` on `Ω`, of the maps `f ∘ x i` pointwise on `Ω` is `f ∘ y` on `Ω` for a map `y` continuous
on `Ω`, and the `x i` converge to `y` pointwise on `Ω`
(`Topology.IsInducing.exists_tendsto_of_tendsto_comp`). If `f '' K` is closed, the limit `g` takes
values in it automatically. This is how a limit in a manifold without
a metric is constructed from a limit measured through an embedding into a normed space.

If `s.domRestrict f` is inducing, then `Function.invFunOn f s`, a right inverse of `f` on `f '' s`
that selects a preimage in `s`, is continuous on `f '' s`
(`Topology.IsInducing.continuousOn_invFunOn`). If moreover `f` is injective on `s`, then the inverse
of the partial equivalence `Set.InjOn.toPartialEquiv f s` is continuous on its target `f '' s`
(`Topology.IsInducing.continuousOn_toPartialEquiv_symm`), so `f` maps `s` homeomorphically onto
`f '' s`.

A continuous injection on a compact set with values in a Hausdorff space restricts to a closed
embedding, so all of this applies to it; see `TauCeti.Topology.Compactness.Compact`.

An inducing map `f : X → Y` with closed range extends an open `V` of `X` to the open
`f V ∪ (range f)ᶜ` of `Y` (`Topology.IsInducing.extendOpens`), whose preimage under `f` is `V`
(`Topology.IsInducing.preimage_extendOpens`).
-/

public section

open Filter Function Set Topology

namespace Topology.IsInducing

variable {X : Type*} [TopologicalSpace X]

/-- If the restriction of `f` to `s` is inducing, then `invFunOn f s`, a right inverse of `f` on
`f '' s` that selects a preimage in `s`, is continuous on `f '' s`. Injectivity of `f` on `s` is not
needed: `f (invFunOn f s y) = y` for `y ∈ f '' s`, and a map into `s` is continuous as soon as its
composite with `s.domRestrict f` is. -/
theorem continuousOn_invFunOn {Y : Type*} [TopologicalSpace Y] [Nonempty X] {f : X → Y}
    {s : Set X} (hf : IsInducing (s.domRestrict f)) : ContinuousOn (invFunOn f s) (f '' s) := by
  let g : f '' s → s := fun y ↦ ⟨invFunOn f s y, invFunOn_mem y.property⟩
  have hg : Continuous g :=
    hf.continuous_iff.2 (continuous_subtypeVal.congr fun y ↦ (invFunOn_eq y.property).symm)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtypeVal.comp hg)

/-- If the restriction of `f` to `s` is inducing and `f` is injective on `s`, then the inverse of
the partial equivalence `hinj.toPartialEquiv f s` is continuous on its target `f '' s`. -/
theorem continuousOn_toPartialEquiv_symm {Y : Type*} [TopologicalSpace Y] [Nonempty X]
    {f : X → Y} {s : Set X} (hf : IsInducing (s.domRestrict f)) (hinj : InjOn f s) :
    ContinuousOn (hinj.toPartialEquiv f s).symm (hinj.toPartialEquiv f s).target := by
  rw [InjOn.toPartialEquiv, BijOn.toPartialEquiv_symm_apply, BijOn.toPartialEquiv_target]
  exact hf.continuousOn_invFunOn

section ExtendOpens

open TopologicalSpace

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y}

end ExtendOpens

end Topology.IsInducing
