/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Dynamics/Flow/Conjugacy.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Dynamics.Flow

/-!
# Conjugacies of flows

This file transports flows along homeomorphisms and collects general consequences of an inducing
map that intertwines two flows. These lemmas transport asymptotic trajectory behavior, enabling
stable and unstable sets to be transferred through coordinate conjugacies.

## Main declarations

* `Homeomorph.conjFlow`: the flow `e ∘ φ t ∘ e.symm` transported along a homeomorphism `e`.
* `Homeomorph.isSemiconjugacy_conjFlow`: `e` semiconjugates a flow to its transport.
* `Topology.IsInducing.tendsto_flow_iff`: an inducing map intertwining two flows transports
  convergence of flow trajectories in either direction.
* `Homeomorph.tendsto_flow_iff`: a homeomorphic semiconjugacy transports convergence of flow
  trajectories in either direction.
* `Homeomorph.map_flow_symm`: the inverse of a homeomorphic semiconjugacy satisfies the
  conjugacy equation in the reverse direction.
-/

public section

open Filter Topology

variable {τ α β : Type*} [TopologicalSpace τ] [TopologicalSpace α] [TopologicalSpace β]

section AddZero

variable [AddZero τ]

end AddZero

namespace Homeomorph

variable (e : α ≃ₜ β)

section AddZero

variable [AddZero τ]

/-- The flow `e ∘ φ t ∘ e.symm` obtained by transporting a flow `φ` along a homeomorphism `e`. -/
def conjFlow (φ : _root_.Flow τ α) : _root_.Flow τ β where
  toFun t y := e (φ t (e.symm y))
  cont' := e.continuous.comp (φ.continuous continuous_fst (e.symm.continuous.comp continuous_snd))
  map_add' t₁ t₂ y := by simp [φ.map_add]
  map_zero' y := by simp

@[simp]
theorem conjFlow_apply (φ : _root_.Flow τ α) (t : τ) (y : β) :
    e.conjFlow φ t y = e (φ t (e.symm y)) :=
  (rfl)

end AddZero

variable [AddMonoid τ] {φ : _root_.Flow τ α} {ψ : _root_.Flow τ β}

end Homeomorph
