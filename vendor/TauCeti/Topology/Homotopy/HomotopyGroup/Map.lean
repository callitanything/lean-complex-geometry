/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyGroup/Map.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Homotopy.GenLoop.Map

/-!
# Functoriality of homotopy groups

Mathlib defines the quotient `HomotopyGroup N X x` of the generalized loop space, and this file
supplies the map induced by a based continuous map (postcomposition of generalized loops, in
`TauCeti.Topology.Homotopy.GenLoop.Map`) on homotopy classes: it respects identity and composition,
handles constant maps and subsingleton targets, and is a monoid homomorphism in positive
dimensions. In dimension one it is Mathlib's induced map `FundamentalGroup.mapOfEq` of fundamental
groups, read through `HomotopyGroup.pi1EquivFundamentalGroup`, so in particular one is bijective
exactly when the other is. Every homotopy group of a subsingleton space is itself a subsingleton
(`HomotopyGroup.subsingleton_of_subsingleton`).

The covering-map isomorphisms on `π_n` for `n ≥ 2`
(`TauCeti.Topology.Homotopy.HomotopyGroup.Covering`) are stated with it.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace HomotopyGroup

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

/-- The map on homotopy classes induced by a based continuous map. -/
@[expose] def map (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (GenLoop.map f hf) fun _ _ h => GenLoop.map_homotopic h f hf

@[simp]
theorem map_mk (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    map f hf (⟦p⟧ : HomotopyGroup N X x) = ⟦GenLoop.map f hf p⟧ :=
  rfl

/-- Every homotopy group of a subsingleton space is a subsingleton: any two generalized loops
in it are equal. This includes dimension zero. -/
instance subsingleton_of_subsingleton [Subsingleton X] : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun f g ↦
    congrArg _ (_root_.GenLoop.ext f g fun _ ↦ Subsingleton.elim _ _)⟩

/-- Identity law: the map induced by the identity continuous map is the identity on homotopy
classes. -/
@[simp]
theorem map_id_apply (a : HomotopyGroup N X x) :
    map (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [map_mk, GenLoop.map_id]
    rfl

/-- Composition law: the map induced by a composite continuous map is the composite of the
induced maps on homotopy classes. -/
@[simp]
theorem map_comp_apply (g : C(Y, Z)) (hg : g y = z) (f : C(X, Y)) (hf : f x = y)
    (a : HomotopyGroup N X x) :
    map g hg (map f hf a) = map (g.comp f) (by simp [hf, hg]) a := by
  refine Quotient.inductionOn a ?_
  intro p
  simp
  -- both sides are now `⟦GenLoop.map (g.comp f) _ p⟧` and differ only in the basepoint proof
  -- carried by `GenLoop.map`, which is proof-irrelevant.
  rfl

/-- The induced map `HomotopyGroup.map` depends only on the underlying continuous map, not on the
chosen proof of the basepoint equation. -/
theorem map_congr {f₁ f₂ : C(X, Y)} (hfe : f₁ = f₂) (h₁ : f₁ x = y) (h₂ : f₂ x = y)
    (a : HomotopyGroup N X x) :
    map f₁ h₁ a = map f₂ h₂ a := by
  subst hfe
  rfl

/-- If `g ∘ f` is the identity, then the induced map of `g` undoes the induced map of `f` on
homotopy classes. -/
theorem map_map_of_comp_eq_id (g : C(Y, X)) (f : C(X, Y)) (hf : f x = y) (hg : g y = x)
    (hgf : g.comp f = ContinuousMap.id X) (a : HomotopyGroup N X x) :
    map g hg (map f hf a) = a := by
  rw [map_comp_apply]
  exact (map_congr hgf _ rfl a).trans (map_id_apply a)

/-- In positive dimensions, the map induced by a based continuous map is a monoid
homomorphism for the standard group structure on homotopy groups. -/
@[expose] def mapHom [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := map f hf
  map_one' := by
    rw [_root_.HomotopyGroup.one_def, map_mk, GenLoop.map_const]
    exact _root_.HomotopyGroup.one_def.symm
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro p q
    simp [_root_.HomotopyGroup.mul_spec (i := Classical.arbitrary N)]
    -- as in `map_comp_apply`, the two sides differ only in the proof-irrelevant basepoint
    -- argument of `GenLoop.map`.
    rfl

@[simp]
theorem map_one [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hf : f x = y) :
    map f hf (1 : HomotopyGroup N X x) = 1 :=
  (mapHom f hf).map_one

end HomotopyGroup
