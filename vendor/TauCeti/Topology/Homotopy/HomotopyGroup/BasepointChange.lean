/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyGroup/BasepointChange.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Collar
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import TauCeti.Topology.PathComponent

/-!
# Base-point change for higher homotopy groups

A path `γ` from `x` to `y` induces an isomorphism `π_n(X, x) ≃* π_n(X, y)`. This file proves
it, in the form
`TauCeti.homotopyGroupMulEquivOfPath : HomotopyGroup N X x ≃* HomotopyGroup N X y` for a finite
nonempty index type `N`, together with its functoriality: transport along a constant path is
the identity, transport along a concatenation is the composite, and transport depends only on
the homotopy class of the path.

The construction of the transported generalized loop and the key canonicity statement — a
homotopy of generalized loops whose boundary traces `γ` ends at the transported loop, up to
homotopy relative to the cube boundary — are in
`TauCeti/Topology/Homotopy/HomotopyGroup/Collar.lean`. Canonicity is what makes all four
properties routine: each is obtained by exhibiting *some* homotopy along the relevant path and
then invoking `TauCeti.GenLoop.HomotopyAlong.homotopic_transport`. The homotopies are:

* concatenating two collar homotopies in the time direction, for the concatenation law;
* the constant homotopy, for the constant path;
* concatenating two collar homotopies in the `i`-th cube direction, for multiplicativity.

Two statements are instead proved by deforming the *outer* half of the collar directly, using
the file-local `transportFamily`, the collar attached to a continuous family: that transport
respects homotopy of generalized loops, which is what makes it descend to homotopy groups, and
that it only depends on the homotopy class of the path.

The group structure enters only through Mathlib's `HomotopyGroup.mul_spec`, which computes a
product as the class of a concatenation `GenLoop.transAt i` in any cube direction `i`.

## Main declarations

* `TauCeti.homotopyGroupTransport`: transport of homotopy classes along a path, with
  `TauCeti.homotopyGroupTransport_refl`, `TauCeti.homotopyGroupTransport_trans` and
  `TauCeti.homotopyGroupTransport_congr`.
* `TauCeti.homotopyGroupEquivOfPath`: transport is a bijection, with inverse the transport
  along the reversed path, with `TauCeti.homotopyGroupEquivOfPath_apply`,
  `TauCeti.homotopyGroupEquivOfPath_symm_apply` and the same four functoriality laws
  `TauCeti.homotopyGroupEquivOfPath_refl`, `TauCeti.homotopyGroupEquivOfPath_trans`,
  `TauCeti.homotopyGroupEquivOfPath_congr` and `TauCeti.homotopyGroupEquivOfPath_symm`, and
  its naturality `TauCeti.map_homotopyGroupEquivOfPath` in the space, also along a path homotopic
  to the image path (`TauCeti.map_homotopyGroupTransport_of_homotopic`). In particular whether a
  map induces bijections on homotopy groups does not depend on the base point within a path
  component (`ContinuousMap.bijective_map_iff_of_path`), and neither does whether it induces
  surjections or injections (`ContinuousMap.surjective_map_iff_of_path`,
  `ContinuousMap.injective_map_iff_of_path`).
* `TauCeti.homotopyGroupMulEquivOfPath`: **a path from `x` to `y` induces a group isomorphism
  `HomotopyGroup N X x ≃* HomotopyGroup N X y`.**
* `TauCeti.nonempty_homotopyGroupMulEquiv`: on a path-connected space, all the homotopy groups
  in a fixed dimension are isomorphic; in particular one of them is trivial exactly when all are
  (`TauCeti.subsingleton_homotopyGroup_of_pathConnectedSpace`), and in positive dimension triviality
  at `x` implies triviality on `pathComponent x` at every point
  (`TauCeti.subsingleton_homotopyGroup_pathComponent`).

## References

This is the higher-dimensional analogue of Mathlib's
`FundamentalGroup.fundamentalGroupMulEquivOfPath`; see Hatcher, *Algebraic Topology*, Section 4.1.
-/

public section
noncomputable section

namespace TauCeti

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

variable {N : Type*} [Fintype N] {X : Type*} [TopologicalSpace X] {x y : X}

/-! ### The collar of a continuous family -/

/-- The collar of a continuous family: `TauCeti.collar` at the constant radius `1 / 2`, so that
each member of the family is transported exactly as in
`TauCeti.GenLoop.transport_apply_eq`. -/
private def transportFamily {P : Type*} [TopologicalSpace P] (F : C(P × (I^N), X))
    (G : C(P × I, X)) (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) :
    C(P × (I^N), X) :=
  collar ⟨fun _ => 1 / 2, continuous_const⟩ F G (fun _ => le_rfl) hFG

private theorem transportFamily_apply {P : Type*} [TopologicalSpace P] (F : C(P × (I^N), X))
    (G : C(P × I, X)) (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) (p : P)
    (z : I^N) :
    transportFamily F G hFG (p, z) =
      if cubeRadius z ≤ 1 / 2 then F (p, cubeScale 2 z)
      else G (p, Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 1 / max (cubeRadius z) (1 / 2))) := by
  rw [transportFamily, collar_apply]
  norm_num

/-- At a parameter where the family restricts to `f` and the path family restricts to `γ`, the
collar of the family is the transport of `f` along `γ`. -/
private theorem transportFamily_apply_eq_transport {P : Type*} [TopologicalSpace P]
    (F : C(P × (I^N), X)) (G : C(P × I, X))
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) {p : P} {γ : Path x y}
    {f : Ω^ N X x} (hF : ∀ z, F (p, z) = f z) (hG : ∀ u, G (p, u) = γ u) (z : I^N) :
    transportFamily F G hFG (p, z) = GenLoop.transport γ f z := by
  rw [transportFamily_apply, GenLoop.transport_apply_eq]
  by_cases hz : cubeRadius z ≤ 1 / 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ite_eq_left_of_eq_true _ _ (eq_true hz), hF]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_right_of_eq_false _ _ (eq_false hz), hG]

/-- On the cube boundary the collar of a family is the endpoint of the path family. -/
private theorem transportFamily_apply_of_mem_boundary {P : Type*} [TopologicalSpace P]
    (F : C(P × (I^N), X)) (G : C(P × I, X))
    (hFG : ∀ p, ∀ z ∈ Cube.boundary N, F (p, z) = G (p, 0)) (p : P) {z : I^N}
    (hz : z ∈ Cube.boundary N) : transportFamily F G hFG (p, z) = G (p, 1) := by
  have hu : cubeRadius z = 1 := (cubeRadius_eq_one_iff z).2 hz
  rw [transportFamily_apply, hu, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    max_eq_left (by norm_num)]
  norm_num [Set.projIcc_right]

namespace GenLoop

/-! ### Transport respects homotopy -/

/-- Transport along a fixed path sends homotopic generalized loops to homotopic generalized
loops. -/
theorem homotopic_transport_of_homotopic (γ : Path x y) {f f' : Ω^ N X x}
    (h : GenLoop.Homotopic f f') :
    GenLoop.Homotopic (transport γ f) (transport γ f') := by
  obtain ⟨K⟩ := h
  have hFG : ∀ s : I, ∀ z ∈ Cube.boundary N,
      K.toContinuousMap (s, z) = (γ.toContinuousMap.comp ContinuousMap.snd) (s, 0) :=
    fun s z hz => (K.eq_fst s hz).trans ((f.property z hz).trans γ.source.symm)
  refine ⟨⟨⟨transportFamily K.toContinuousMap
    (γ.toContinuousMap.comp ContinuousMap.snd) hFG, ?_, ?_⟩, ?_⟩⟩
  · intro z
    exact transportFamily_apply_eq_transport _ _ hFG (fun w => K.apply_zero w) (fun _ => rfl) z
  · intro z
    exact transportFamily_apply_eq_transport _ _ hFG (fun w => K.apply_one w) (fun _ => rfl) z
  · intro t z hz
    exact (transportFamily_apply_of_mem_boundary _ _ hFG t hz).trans
      (γ.target.trans ((transport γ f).property z hz).symm)

/-- Transport along homotopic paths gives homotopic generalized loops. -/
theorem homotopic_transport_of_path_homotopic {γ δ : Path x y} (h : γ.Homotopic δ)
    (f : Ω^ N X x) : GenLoop.Homotopic (transport γ f) (transport δ f) := by
  obtain ⟨G⟩ := h
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := by simp
  have h1 : (1 : I) ∈ ({0, 1} : Set I) := by simp
  have hFG : ∀ s : I, ∀ z ∈ Cube.boundary N,
      ((f : C(I^N, X)).comp ContinuousMap.snd) (s, z) = G.toContinuousMap (s, 0) :=
    fun s z hz => (f.property z hz).trans (γ.source.symm.trans (G.eq_fst s h0).symm)
  refine ⟨⟨⟨transportFamily ((f : C(I^N, X)).comp ContinuousMap.snd) G.toContinuousMap hFG,
    ?_, ?_⟩, ?_⟩⟩
  · intro w
    exact transportFamily_apply_eq_transport _ _ hFG (fun _ => rfl) (fun u => G.apply_zero u) w
  · intro w
    exact transportFamily_apply_eq_transport _ _ hFG (fun _ => rfl) (fun u => G.apply_one u) w
  · intro t w hw
    exact (transportFamily_apply_of_mem_boundary _ _ hFG t hw).trans
      ((G.eq_fst t h1).trans (γ.target.trans ((transport γ f).property w hw).symm))

/-! ### Functoriality of transport -/

/-- The constant homotopy is a homotopy along the constant path. -/
def HomotopyAlong.refl (f : Ω^ N X x) : HomotopyAlong (Path.refl x) f f :=
  HomotopyAlong.ofHomotopyRel (ContinuousMap.HomotopyRel.refl _ _)

/-- Transport along a constant path does nothing, up to homotopy. -/
theorem homotopic_transport_refl (f : Ω^ N X x) :
    GenLoop.Homotopic f (transport (Path.refl x) f) :=
  (HomotopyAlong.refl f).homotopic_transport

/-- Concatenating two homotopies along paths, in the time direction, gives a homotopy along the
concatenated path. -/
def HomotopyAlong.trans {w : X} {γ : Path x y} {δ : Path y w} {f : Ω^ N X x} {g : Ω^ N X y}
    {k : Ω^ N X w} (h₁ : HomotopyAlong γ f g) (h₂ : HomotopyAlong δ g k) :
    HomotopyAlong (γ.trans δ) f k where
  toHomotopy := h₁.toHomotopy.trans h₂.toHomotopy
  map_boundary t z hz := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact h₁.map_boundary _ z hz
    · exact h₂.map_boundary _ z hz

/-- Transport along a concatenation is the composite of the transports. -/
theorem homotopic_transport_trans {w : X} (γ : Path x y) (δ : Path y w) (f : Ω^ N X x) :
    GenLoop.Homotopic (transport δ (transport γ f)) (transport (γ.trans δ) f) :=
  ((collarHomotopyAlong γ f).trans (collarHomotopyAlong δ (transport γ f))).homotopic_transport

/-! ### Transport and concatenation of generalized loops -/

/-! ### Naturality of transport -/

end GenLoop

/-! ### Base-point change on homotopy groups -/

/-- Transport of homotopy classes along a path. -/
def homotopyGroupTransport (γ : Path x y) :
    HomotopyGroup N X x → HomotopyGroup N X y :=
  Quotient.map (GenLoop.transport γ) fun _ _ h =>
    GenLoop.homotopic_transport_of_homotopic γ h

/-- Transport along the constant path is the identity on homotopy groups. -/
@[simp]
theorem homotopyGroupTransport_refl :
    homotopyGroupTransport (N := N) (Path.refl x) = id := by
  funext a
  refine Quotient.inductionOn a fun f => ?_
  exact (Quotient.sound (GenLoop.homotopic_transport_refl f)).symm

/-- Transport along a concatenation of paths is the composite of the two transports. -/
@[simp]
theorem homotopyGroupTransport_trans {w : X} (γ : Path x y) (δ : Path y w) :
    homotopyGroupTransport (N := N) (γ.trans δ) =
      homotopyGroupTransport δ ∘ homotopyGroupTransport γ := by
  funext a
  refine Quotient.inductionOn a fun f => ?_
  exact (Quotient.sound (GenLoop.homotopic_transport_trans γ δ f)).symm

/-- Homotopic paths induce the same transport on homotopy groups. -/
theorem homotopyGroupTransport_congr {γ δ : Path x y} (h : γ.Homotopic δ) :
    homotopyGroupTransport (N := N) γ = homotopyGroupTransport δ := by
  funext a
  refine Quotient.inductionOn a fun f => ?_
  exact Quotient.sound (GenLoop.homotopic_transport_of_path_homotopic h f)

/-- Transport along a path is a bijection on homotopy classes, with inverse the transport
along the reversed path. -/
def homotopyGroupEquivOfPath (γ : Path x y) :
    HomotopyGroup N X x ≃ HomotopyGroup N X y where
  toFun := homotopyGroupTransport γ
  invFun := homotopyGroupTransport γ.symm
  left_inv a := by
    have h := congrFun (homotopyGroupTransport_trans (N := N) γ γ.symm) a
    rw [homotopyGroupTransport_congr (Path.Homotopic.trans_symm γ),
      homotopyGroupTransport_refl] at h
    exact h.symm
  right_inv a := by
    have h := congrFun (homotopyGroupTransport_trans (N := N) γ.symm γ) a
    rw [homotopyGroupTransport_congr (Path.Homotopic.symm_trans γ),
      homotopyGroupTransport_refl] at h
    exact h.symm

omit [Fintype N] in
/-- On a path-connected space, a homotopy group that is trivial at one base point is trivial at
every base point. -/
theorem subsingleton_homotopyGroup_of_pathConnectedSpace [Finite N] [PathConnectedSpace X]
    (_ : Subsingleton (HomotopyGroup N X x)) : Subsingleton (HomotopyGroup N X y) :=
  have : Fintype N := Fintype.ofFinite N
  (homotopyGroupEquivOfPath (PathConnectedSpace.somePath y x)).subsingleton

end TauCeti
