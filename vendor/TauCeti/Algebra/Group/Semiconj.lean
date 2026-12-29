/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Group/Semiconj.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Group.Semiconj.Defs
import Mathlib.Tactic.Group

/-!
# Semiconjugation lemmas

If `F * T ^ q = T * F` in a monoid (so `F` conjugates `T ^ q` to `T` when `F` is invertible), then
iterating gives `F ^ k * T ^ q ^ k = T * F ^ k`. In a group with `F = φ⁻¹` this is the familiar
consequence `φ ^ k τ φ⁻ᵏ = τ ^ q ^ k` of the relation `φ τ φ⁻¹ = τ ^ q` between a Frobenius
element and a tame inertia generator.

For endomorphism-like maps whose multiplication is composition (`IsMulApplyEqComp`), a
semiconjugation `g * A = B * g` acts pointwise as `g (A v) = B (g v)` (`SemiconjBy.apply_apply`,
with the `Commute` specialization `Commute.apply_apply`). When the maps also preserve `0`
(`ZeroHomClass`), `g` maps the kernel of `A` into the kernel of `B` (`SemiconjBy.apply_eq_zero`).

## Main results

* `SemiconjBy.pow_left_pow_pow`: if `F` semiconjugates `T ^ q` to `T`, then `F ^ k`
  semiconjugates `T ^ q ^ k` to `T`.
* `MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow`: if `u (φ τ φ⁻¹) = u τ ^ q` for a monoid
  hom `u` out of a group, then `u φ⁻¹` semiconjugates `u τ ^ q` to `u τ`.
* `SemiconjBy.apply_apply`, `Commute.apply_apply`: pointwise form `g (A v) = B (g v)` (resp.
  `f (g v) = g (f v)`) of a semiconjugation or commutation of endomorphism-like maps.
* `SemiconjBy.apply_eq_zero`: if `g * A = B * g` and `A v = 0`, then `B (g v) = 0`.
-/

public section

/-- If `g * A = B * g` for endomorphism-like maps, then `g (A v) = B (g v)`. -/
theorem SemiconjBy.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {g A B : F} (h : SemiconjBy g A B) (v : M) : g (A v) = B (g v) := by
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

/-- If `f * g = g * f` for endomorphism-like maps, then `f (g v) = g (f v)`.

This specializes `SemiconjBy.apply_apply` to `Commute` so dot notation `h.apply_apply` is available
on `h : Commute f g`. -/
theorem Commute.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {f g : F} (h : Commute f g) (v : M) : f (g v) = g (f v) :=
  SemiconjBy.apply_apply h v
