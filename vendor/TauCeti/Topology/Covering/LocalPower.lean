/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Covering/LocalPower.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Maps that are locally the power map `w ↦ w ^ e`

A map `f : X → Y` is *locally the `e`-th power map at `x`* (`TauCeti.IsLocalPowerAt f x e`) if, in
some chart `φ : X → ℂ` centred at `x` and some chart `ψ : Y → ℂ` centred at `f x`, it reads as
`w ↦ w ^ e`. This is the local model of a topological branched covering of surfaces at a point of
local degree `e`: unbranched points are those with `e = 1`, and a branch point of a branched
covering of the sphere has some `e > 1` there.

The charts are only homeomorphisms onto open subsets of `ℂ`, with no compatibility between them,
so the exponent cannot be read off as an order of vanishing. It is nevertheless a topological
invariant of `f` at `x`, because it counts preimages: on every small enough neighbourhood `V` of
`x`, every point `y ≠ f x` close enough to `f x` has exactly `e` preimages in `V`
(`TauCeti.IsLocalPowerAt.exists_ncard_inter_preimage_eq`). Two pairs of charts exhibiting `f` as a
power map at `x` therefore exhibit the same power (`TauCeti.IsLocalPowerAt.unique`). The same count
is what adds up the local degrees over a fibre of a finite branched covering.

## Main definitions

* `TauCeti.IsLocalPowerAt f x e`: `f` is `w ↦ w ^ e` near `x`, in charts centred at `x` and
  `f x`.

## Main results

* `TauCeti.IsLocalPowerAt.ne_zero`: the exponent is positive.
* `TauCeti.IsLocalPowerAt.continuousAt`: a local power map is continuous at the modelled point.
* `TauCeti.IsLocalPowerAt.eventually_ne`: `x` is isolated in its fibre.
* `TauCeti.IsLocalPowerAt.exists_ncard_inter_preimage_eq`: the exponent counts the preimages near
  `x` of the points near `f x`.
* `TauCeti.IsLocalPowerAt.unique`: the exponent is determined by `f` and `x`.
* `TauCeti.IsLocalPowerAt.eq_one_iff_exists_injOn`: the exponent is `1` exactly when `f` is
  injective near `x`, so the branch points are the points of exponent `> 1`.
* `TauCeti.IsLocalPowerAt.comp_homeomorph`: invariance under a homeomorphism of the source.
* `IsLocalHomeomorphOn.isLocalPowerAt_one`: a local homeomorphism is locally the first power map
  wherever the target has a chart.
* `TauCeti.isLocalPowerAt_id`: the identity is locally the first power map wherever there is a
  chart.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 2.1 (the local model `z ↦ z ^ k`) and §4 (its exponent as a local preimage count).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} {e : ℕ}

/-- The map `f` is **locally the `e`-th power map at `x`**: there are a chart `φ` of `X` centred at
`x` and a chart `ψ` of `Y` centred at `f x` such that `f` maps the source of `φ` into the source of
`ψ` and `ψ (f (φ.symm w)) = w ^ e` for every `w` in the image of `φ`. The exponent is positive
(`TauCeti.IsLocalPowerAt.ne_zero`) and unique
(`TauCeti.IsLocalPowerAt.unique`). -/
def IsLocalPowerAt (f : X → Y) (x : X) (e : ℕ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph Y ℂ),
    x ∈ φ.source ∧ MapsTo f φ.source ψ.source ∧ φ x = 0 ∧ ψ (f x) = 0 ∧
      ∀ w ∈ φ.target, ψ (f (φ.symm w)) = w ^ e

/-- Unfolding `TauCeti.IsLocalPowerAt`. -/
theorem isLocalPowerAt_iff :
    IsLocalPowerAt f x e ↔ ∃ (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph Y ℂ),
      x ∈ φ.source ∧ MapsTo f φ.source ψ.source ∧ φ x = 0 ∧ ψ (f x) = 0 ∧
        ∀ w ∈ φ.target, ψ (f (φ.symm w)) = w ^ e :=
  Iff.rfl

namespace IsLocalPowerAt

/-- The exponent of a local power map is positive: `w ↦ w ^ 0` does not vanish at `0`. -/
theorem ne_zero (h : IsLocalPowerAt f x e) : e ≠ 0 := by
  obtain ⟨φ, ψ, hx, -, hφx, hψx, hpow⟩ := h
  rintro rfl
  have h0 := hpow 0 (hφx ▸ φ.map_source hx)
  rw [← hφx, φ.left_inv hx, hψx, pow_zero] at h0
  exact zero_ne_one h0

/-- A point at which `f` is locally a power map is isolated in its fibre. -/
theorem eventually_ne (h : IsLocalPowerAt f x e) : ∀ᶠ x' in 𝓝[≠] x, f x' ≠ f x := by
  have he := h.ne_zero
  obtain ⟨φ, ψ, hx, -, hφx, hψx, hpow⟩ := h
  filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hx), self_mem_nhdsWithin]
    with x' hx' hne heq
  refine hne (φ.injOn hx' hx ?_)
  rw [hφx, ← pow_eq_zero_iff he, ← hpow _ (φ.map_source hx'), φ.left_inv hx', heq, hψx]

end IsLocalPowerAt

end TauCeti

open TauCeti
