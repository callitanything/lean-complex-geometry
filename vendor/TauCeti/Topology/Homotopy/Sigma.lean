/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/Sigma.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.ContinuousMap.Sigma
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Paths and homotopies in a disjoint union

A path in a disjoint union `Σ i, X i` never leaves the summand it starts in, because the unit
interval is connected: this is Mathlib's `ContinuousMap.exists_lift_sigma`. This file draws the
consequences that the fundamental groupoid of a disjoint union needs: the two endpoints of a path
lie in the same summand, and a path between two points of the `i`-th summand is the image of a
path in that summand; both also for path homotopy classes.

In the other direction, maps out of a disjoint union are homotopic as soon as their restrictions
to the summands are: homotopies of the summands glue to a homotopy of the map they define
(`ContinuousMap.Homotopy.sigma`). Since the summands are open, no compatibility between the
homotopies is needed.

The inclusion of a summand is spelled out as the anonymous bundled map
`⟨Sigma.mk i, continuous_sigmaMk⟩` rather than `ContinuousMap.sigmaMk i`, because only the former
has an application that reduces definitionally, which the dependently typed rewrites downstream
need.

## Main declarations

* `Path.sigma_fst_eq`: the endpoints of a path in a disjoint union lie in the same summand.
* `Path.exists_map_sigmaMk_eq`: **a path between two points of the `i`-th summand is the image
  of a path in that summand.**
* `Path.Homotopic.Quotient.sigma_fst_eq`, `Path.Homotopic.Quotient.exists_map_sigmaMk_eq`: the
  same for path homotopy classes.
* `ContinuousMap.Homotopy.sigma` and `ContinuousMap.Homotopic.sigma`: homotopies of the summands of
  a map out of a disjoint union glue to a homotopy of the map.
-/

public section

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

namespace Path

namespace Homotopic.Quotient

end Homotopic.Quotient

end Path

namespace ContinuousMap

open unitInterval

variable {Y : Type*} [TopologicalSpace Y] {f g : ∀ i, C(X i, Y)}

/-- **Homotopies of the summands glue.** A family of homotopies `f i ≃ g i` of maps out of the
summands of a disjoint union is a homotopy of the maps `ContinuousMap.sigma f` and
`ContinuousMap.sigma g` out of the disjoint union. -/
def Homotopy.sigma (H : ∀ i, (f i).Homotopy (g i)) :
    (sigma f).Homotopy (sigma g) where
  toFun p := H p.2.1 (p.1, p.2.2)
  -- Through `I × Σ i, X i ≃ₜ Σ i, X i × I`, the map is `H i ∘ swap` on the `i`-th summand.
  continuous_toFun := by
    have : Continuous fun q : Σ i, X i × I ↦ H q.1 (q.2.2, q.2.1) :=
      continuous_sigma fun i ↦
        ((H i).continuous.comp continuous_swap : Continuous fun q : X i × I ↦ H i (q.2, q.1))
    exact this.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  map_zero_left x := (H x.1).apply_zero x.2
  map_one_left x := (H x.1).apply_one x.2

/-- Maps out of a disjoint union whose restrictions to the summands are homotopic are
homotopic. -/
theorem Homotopic.sigma (h : ∀ i, (f i).Homotopic (g i)) :
    (sigma f).Homotopic (sigma g) :=
  ⟨Homotopy.sigma fun i ↦ (h i).some⟩

end ContinuousMap
