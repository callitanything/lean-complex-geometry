/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Set/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Set.Prod
public import Mathlib.Basic.Finite.Defs

/-!
# Graphs and fibre products of functions

This file adds to Mathlib's API for graphs of functions over a set and for the fibre product
`Function.Pullback f g` of two functions with a common codomain.

## Main results

* `Set.mem_image_prodMk_self_snd_iff`: membership in the swapped graph over a set.
* `Set.graphOn_const`: the graph of a constant function over `s` is a horizontal slice `s ×ˢ {b}`.
* `Set.range_prodMk_const`, `Set.range_const_prodMk`: the ranges of `x ↦ (f x, b)` and
  `x ↦ (b, f x)` are the slices `range f ×ˢ {b}` and `{b} ×ˢ range f`.
* `Set.range_prodMk_const_inter_range_const_prodMk`: a horizontal and a vertical such slice meet
  in exactly one point.
* `Set.preimage_prodMk_singleton`: the fibre of `x ↦ (f x, g x)` over `(b, c)` is the
  intersection of the fibres of `f` over `b` and of `g` over `c`.
* `Set.range_restrict_prod`: the values of `f` on pairs of points of `s` and `t` form the image of
  `s ×ˢ t`.
* `Function.Pullback.ext`: a point of the fibre product is determined by its two coordinates.
* `Function.Pullback.fst_mk`, `Function.Pullback.snd_mk`: the projections of a point given by its
  coordinates.
* `Function.Pullback.fstPreimageEquiv`: the fibre of the projection `X ×_Y Z → X` over `x` is the
  fibre of `g` over `f x`.
-/

public section

open Function

variable {X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- A point of the fibre product `X ×_Y Z` is determined by its two coordinates. -/
@[ext]
theorem Function.Pullback.ext {p q : f.Pullback g} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The fibre over `x` of the projection `X ×_Y Z → X` of the fibre product of `f` and `g` is the
fibre of `g` over `f x`. -/
def Function.Pullback.fstPreimageEquiv (x : X) :
    (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ≃ g ⁻¹' {f x} where
  toFun y := ⟨y.val.snd, y.val.property.symm.trans (congrArg f y.property)⟩
  invFun z := ⟨⟨(x, z.val), z.property.symm⟩, rfl⟩
  left_inv y := Subtype.ext (Pullback.ext y.property.symm rfl)
  right_inv _ := rfl

/-- The fibre of the first pullback projection over `x` is finite exactly when the original
fibre over `f x` is finite. -/
@[simp]
theorem Function.Pullback.finite_preimage_fst_singleton_iff (x : X) :
    Finite ((Pullback.fst : f.Pullback g → X) ⁻¹' {x}) ↔ Finite (g ⁻¹' {f x}) :=
  (Pullback.fstPreimageEquiv x).finite_iff
