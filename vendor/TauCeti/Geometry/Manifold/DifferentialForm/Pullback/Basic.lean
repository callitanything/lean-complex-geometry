/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Pullback/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pullback of rough bundle-valued differential forms

Pullback precomposes each alternating map with the manifold derivative. Its value fiber
at `x` is the original fiber at `f x`, so it works without a trivialization of the value
bundle. Both within-set and unrestricted pullbacks are total; their chain rules carry
the differentiability and unique-derivative hypotheses of Mathlib's `mfderivWithin`.
For a trivial value bundle, `mpullbackWithin` and `mpullback` retain the fixed coefficient
space. On model spaces they agree with precomposition by the Fréchet derivative.
Pullback at `x` only depends on the germ of `f` at `x`, within-set pullback at `x` only on the
value at `x` and the germ within the set, and when the derivative of `f` at `x`
is surjective it determines the form at `f x`. Pullback along a constant map sends every form
of positive degree to zero (`TauCeti.mpullback_const`). On a normed space, the pullback along a
translate `w ↦ u (w + c)` is the pullback along `u` at the translated point
(`TauCeti.mpullback_comp_add_right`), and on the plane `ℝ × ℝ` exchanging the coordinates changes
the sign of a two-form on the standard frame (`TauCeti.mpullback_comp_prod_swap_apply`).

This construction follows Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14. The proofs reuse Mathlib's manifold chain rule and alternating-map composition.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter
open scoped Manifold Topology

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace M''] [ChartedSpace H'' M''] {I'' : ModelWithCorners ℝ E'' H''}
  {k : ℕ}

section Definitions

variable {V : M' → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)]

/-- Pullback using the derivative within `s`; the value bundle is pulled back along `f`. -/
def bundleMpullbackWithin (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) (ω : RoughBundleForm I' M' V k) :
    RoughBundleForm I M (fun x ↦ V (f x)) k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderivWithin I I' f s x)

/-- Evaluation of within-set pullback on tangent vectors. -/
@[simp]
theorem bundleMpullbackWithin_apply (f : M → M') (s : Set M)
    (ω : RoughBundleForm I' M' V k) (x : M) (v : Fin k → TangentSpace I x) :
    bundleMpullbackWithin I I' f s ω x v =
      ω (f x) (fun i ↦ mfderivWithin I I' f s x (v i)) := (rfl)

/-- Within-set pullback preserves the zero form. -/
@[simp]
theorem bundleMpullbackWithin_zero (f : M → M') (s : Set M) :
    bundleMpullbackWithin I I' f s (0 : RoughBundleForm I' M' V k) = 0 := by
  ext x v
  simp

/-- Within-set pullback distributes over addition. -/
@[simp]
theorem bundleMpullbackWithin_add [∀ y, ContinuousAdd (V y)] (f : M → M') (s : Set M)
    (ω η : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (ω + η) =
      bundleMpullbackWithin I I' f s ω + bundleMpullbackWithin I I' f s η := by
  ext x v
  simp

/-- Within-set pullback commutes with scalar multiplication of the values, by any scalars
acting continuously on the fibres and commuting with the real action. -/
@[simp]
theorem bundleMpullbackWithin_smul {S : Type*} [Monoid S] [∀ y, DistribMulAction S (V y)]
    [∀ y, ContinuousConstSMul S (V y)] [∀ y, SMulCommClass ℝ S (V y)]
    (f : M → M') (s : Set M) (c : S) (ω : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (c • ω) = c • bundleMpullbackWithin I I' f s ω := by
  ext x v
  simp

end Definitions

section Identity

variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)]

end Identity

section Composition

variable {V : M'' → Type*} [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)]
  [∀ z, TopologicalSpace (V z)]

end Composition

section FixedCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul ℝ F]

end FixedCoefficients

section NormedCoefficients

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end NormedCoefficients
end TauCeti
