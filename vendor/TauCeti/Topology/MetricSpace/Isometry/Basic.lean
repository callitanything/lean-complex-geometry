/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Isometry/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Splitting tuples of coordinates is an isometry

For a pseudo-emetric space `α`, the identification `Fin.initLastIsometry α n` of
`Fin (n + 1) → α` with `(Fin n → α) × α`, sending `x` to `(Fin.init x, x (Fin.last n))`, is an
isometry for the sup distances. It is `Fin.appendIsometry n 1` read backwards, with the second
factor `Fin 1 → α` identified with `α`.

So it carries balls, closed balls and spheres around the origin onto the corresponding products: a
ball onto the product of balls, and a sphere onto the union of `sphere ×ˢ closedBall` and
`closedBall ×ˢ sphere`. This is how the characteristic map of a cell of a product with an interval
splits off the interval coordinate.

The same holds for Mathlib's splitting `(Fin.appendIsometryOfEq h).symm` of `Fin n → α` into
`(Fin m → α) × (Fin l → α)` when `m + l = n`, which splits the coordinates of a product cell.

## Main declarations

* `Fin.initLastIsometry`: the isometry `(Fin (n + 1) → α) ≃ᵢ (Fin n → α) × α`.
* `Fin.image_ball_initLastIsometry`, `Fin.image_closedBall_initLastIsometry`,
  `Fin.image_sphere_initLastIsometry`, `Fin.preimage_ball_prod_initLastIsometry`: its images of
  balls, closed balls and spheres around the origin, and its preimage of a product of balls.
* `Fin.image_ball_appendIsometryOfEq_symm`, `Fin.image_closedBall_appendIsometryOfEq_symm`,
  `Fin.image_sphere_appendIsometryOfEq_symm`: the same images for the splitting of `Fin n → α`
  into `(Fin m → α) × (Fin l → α)`, with the membership forms
  `Fin.mem_ball_iff_appendIsometryOfEq_symm`, `Fin.mem_closedBall_iff_appendIsometryOfEq_symm` and
  `Fin.mem_sphere_iff_appendIsometryOfEq_symm`.
-/

public section

noncomputable section

open Metric Set

namespace Fin

section PseudoEMetricSpace

variable (α : Type*) [PseudoEMetricSpace α]

variable {α}

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` sends the origin to the origin. -/
theorem appendIsometryOfEq_symm_zero [Zero α] {m l n : ℕ} (h : m + l = n) :
    (appendIsometryOfEq (α := α) h).symm 0 = 0 := by
  ext <;> simp

end PseudoEMetricSpace

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α] [Zero α]

variable {m l n : ℕ} (h : m + l = n) (r : ℝ)

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the ball of radius `r` around the
origin onto the product of the balls of radius `r` around the origin. -/
theorem image_ball_appendIsometryOfEq_symm :
    (appendIsometryOfEq (α := α) h).symm '' ball 0 r = ball 0 r ×ˢ ball 0 r := by
  rw [IsometryEquiv.image_ball, appendIsometryOfEq_symm_zero, ball_prod_same, Prod.zero_eq_mk]

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the closed ball of radius `r`
around the origin onto the product of the closed balls of radius `r` around the origin. -/
theorem image_closedBall_appendIsometryOfEq_symm :
    (appendIsometryOfEq (α := α) h).symm '' closedBall 0 r = closedBall 0 r ×ˢ closedBall 0 r := by
  rw [IsometryEquiv.image_closedBall, appendIsometryOfEq_symm_zero, closedBall_prod_same,
    Prod.zero_eq_mk]

/-- Splitting `Fin n → α` into `(Fin m → α) × (Fin l → α)` carries the sphere of radius `r` around
the origin onto the union of `sphere ×ˢ closedBall` and `closedBall ×ˢ sphere` of radius `r` around
the origin. -/
theorem image_sphere_appendIsometryOfEq_symm :
    (appendIsometryOfEq (α := α) h).symm '' sphere 0 r =
      sphere 0 r ×ˢ closedBall 0 r ∪ closedBall 0 r ×ˢ sphere 0 r := by
  rw [IsometryEquiv.image_sphere, appendIsometryOfEq_symm_zero, sphere_prod, Prod.fst_zero,
    Prod.snd_zero]

variable {r}

/-- A point lies in the ball of radius `r` around the origin if and only if both parts of its
splitting into `(Fin m → α) × (Fin l → α)` do. -/
theorem mem_ball_iff_appendIsometryOfEq_symm {x : Fin n → α} :
    x ∈ ball 0 r ↔
      ((appendIsometryOfEq h).symm x).1 ∈ ball 0 r ∧
        ((appendIsometryOfEq h).symm x).2 ∈ ball 0 r := by
  rw [← mem_prod, ← image_ball_appendIsometryOfEq_symm h,
    (appendIsometryOfEq h).symm.injective.mem_set_image]

end PseudoMetricSpace

end Fin
