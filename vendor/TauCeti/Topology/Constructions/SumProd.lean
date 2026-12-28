/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Constructions/SumProd.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.LocalAtTarget

/-!
# Interiors and fibres in product spaces

A subset of a product has empty interior if its vertical fibres over a dense set of base
points have empty interior. This lets fibrewise empty-interior results apply to subsets of
arbitrary topological products, without countability, separation, or finite-dimensionality
assumptions on either factor.
In particular, graphs with values in a space without isolated points have empty interior.
The interior of the preimage of a set under a projection is the preimage of its interior
(`TauCeti.interior_preimage_fst`, `TauCeti.interior_preimage_snd`), so the vertical and
horizontal lines through non-isolated points have empty interior.

The file also records the underlying function of the homeomorphism between functions on a
sum type and pairs of functions, identifies a disjoint union of copies of one space, indexed by
a discrete space, with a product (`Homeomorph.sigmaEquivProd`), bundles a family of fibre
homeomorphisms into a homeomorphism of sigma types (`Homeomorph.sigmaCongrRight`), and splits a
subspace of a disjoint union into its parts in the two summands (`Homeomorph.subtypeSum`).

Finally, a function on a product that is eventually constant near a point has eventually constant
slices through that point (`Filter.EventuallyEq.prodMk_right_nhds`,
`Filter.EventuallyEq.prodMk_left_nhds`). If `g` has a cluster point `b` along a filter along
which `f` tends to `a`, then `(a, b)` is a cluster point of `t ↦ (f t, g t)`
(`MapClusterPt.prodMk_of_tendsto`). A map on `α × β`, with `α` linearly ordered, that is
equal to `(s, t) ↦ g t` on a closed half-space `s ≤ a` or `s ≥ a` agrees with it near every point
of the open half-space (`TauCeti.eventuallyEq_comp_snd_of_lt`,
`TauCeti.eventuallyEq_comp_snd_of_gt`). A function on a product that is continuous at every
point of the graph of a map over a set, where the map is continuous, restricts to a continuous map
on that graph (`TauCeti.continuousOn_comp_prodMk_of_continuousAt`,
`TauCeti.continuous_comp_prodMk_of_continuousAt`). Pairing with a fixed point `x` sends a
filter `l` to `𝓝 x ×ˢ l` (`TauCeti.tendsto_prodMk_right_nhds`). A map of `X × Y` continuous on
`univ ×ˢ S` and sending it into `univ ×ˢ S'` restricts to a continuous map `X × S → X' × S'`
(`ContinuousOn.continuous_restrict_univ_prod`). If a family `g i` tends jointly to a filter `la`
near `z` along a filter `l`, then each member of `la` receives a common open neighbourhood of `z`
under `g i` for all `i` eventually along `l` (`Filter.Tendsto.exists_isOpen_eventually_mapsTo`).
-/

public section

open Filter Set Topology

/-- A family of homeomorphisms `∀ a, β₁ a ≃ₜ β₂ a` induces a homeomorphism between
`Σ a, β₁ a` and `Σ a, β₂ a`. -/
def Homeomorph.sigmaCongrRight {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) : (Σ a, β₁ a) ≃ₜ Σ a, β₂ a where
  toEquiv := Equiv.sigmaCongrRight fun a ↦ (F a).toEquiv
  continuous_toFun := Continuous.sigma_map (f₁ := id) fun a ↦ (F a).continuous
  continuous_invFun := Continuous.sigma_map (f₁ := id) fun a ↦ (F a).symm.continuous

/-- `Homeomorph.sigmaCongrRight F` applies `F a` on each summand `a`. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_apply {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) (p : Σ a, β₁ a) :
    Homeomorph.sigmaCongrRight F p = ⟨p.1, F p.1 p.2⟩ :=
  (rfl)

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset of a product has empty interior if its vertical fibres over a dense set of base
points have empty interior. -/
theorem interior_eq_empty_of_dense_setOf_interior_preimage_prodMk_eq_empty {s : Set (X × Y)}
    (hs : Dense {x | interior (Prod.mk x ⁻¹' s) = ∅}) : interior s = ∅ := by
  by_contra h
  obtain ⟨_, hx, ⟨x, y⟩, hxy, rfl⟩ := hs.exists_mem_open (isOpenMap_fst _ isOpen_interior)
    ((ne_empty_iff_nonempty.mp h).image _)
  exact hx.le (preimage_interior_subset_interior_preimage (Continuous.prodMk_right x) hxy)

/-- A subset of a product has empty interior if every vertical fibre has empty interior. -/
theorem interior_eq_empty_of_forall_interior_preimage_prodMk_eq_empty {s : Set (X × Y)}
    (hs : ∀ x, interior (Prod.mk x ⁻¹' s) = ∅) : interior s = ∅ :=
  interior_eq_empty_of_dense_setOf_interior_preimage_prodMk_eq_empty <| by simp [hs]

end TauCeti
