/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/GenLoop/Loop.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Homotopy.GenLoop.Map

/-!
# Currying a loop direction of generalized loops

Mathlib's generalized loops `Ω^ N X x` are the maps `I^N → X` sending the cube boundary to `x`.
Reindexing the cube directions along `M ≃ N` is a homeomorphism `GenLoop.congr`, and Mathlib's
`GenLoop.genLoopGenLoopEquiv` curries `Ω^ M (Ω^ N X x) const ≃ₜ Ω^ (M ⊕ N) X x`. This file
specializes the latter to a single extra direction, which is the path parameter of the loop space
`Ω X x`: cube loops in the directions `M` of `Ω X x`, based at the constant loop, are cube loops of
`X` in the directions `M ⊕ Fin 1`, and, for `Fin k`, in `k + 1` directions. These are statements
about the topology of spaces of cube loops, and use no homotopy groups.

## Main declarations

* `GenLoop.genLoopLoopSumHomeomorph`: `Ω^ M (Ω X x) (refl x) ≃ₜ Ω^ (M ⊕ Fin 1) X x`.
* `GenLoop.genLoopLoopHomeomorph`: `Ω^ (Fin k) (Ω X x) (refl x) ≃ₜ Ω^ (Fin (k + 1)) X x`.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace GenLoop

variable {M N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

@[simp]
theorem congr_apply (e : M ≃ N) (p : Ω^ M X x) (t : I^N) :
    _root_.GenLoop.congr x e p t = p fun m => t (e m) :=
  rfl

/-- Reindexing the cube directions commutes with pushing forward along a based map. -/
theorem congr_map (e : M ≃ N) (f : C(X, Y)) (hf : f x = y) (p : Ω^ M X x) :
    _root_.GenLoop.congr y e (map f hf p) = map f hf (_root_.GenLoop.congr x e p) :=
  ext _ _ fun _ => by simp only [congr_apply, map_apply]

section Loop

end Loop

/-! ### Concatenation under reindexing and currying -/

section Transport

variable [DecidableEq M] [DecidableEq N]

end Transport

end GenLoop
