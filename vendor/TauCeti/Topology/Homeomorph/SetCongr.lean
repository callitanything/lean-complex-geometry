/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homeomorph/SetCongr.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms that retype points of subspaces

This file records how Mathlib's `Homeomorph.setCongr`, the homeomorphism between the subtypes of
two equal sets, acts on points in both directions. It also identifies a subspace `t` of `X`
contained in `s` with the subspace `Subtype.val ⁻¹' t` of `s`, and the fibre `f ⁻¹' {y}` of a map
with the subtype `{x // f x = y}`.

## Main results

* `Homeomorph.setCongr_apply`: `setCongr` retypes a point without moving it.
* `Homeomorph.setCongr_symm_apply`: its inverse also retypes a point without moving it.
* `Homeomorph.Set.preimageVal`: for `t ⊆ s`, the subspace `Subtype.val ⁻¹' t` of `s` is
  homeomorphic to `t`.
* `Homeomorph.Set.preimageSingleton`: the fibre `f ⁻¹' {y}` of a map from a topological space is
  homeomorphic to the subtype `{x // f x = y}`.
-/

public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- `Homeomorph.setCongr` retypes a point without moving it. This is the homeomorphism counterpart
of Mathlib's `Set.equivOfEq_apply`, which does not match through the homeomorphism constructor. -/
@[simp]
theorem setCongr_apply {s t : Set X} (h : s = t) (x : s) :
    setCongr h x = ⟨x, h ▸ x.property⟩ :=
  rfl

end Homeomorph
