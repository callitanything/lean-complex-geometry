/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Rough differential forms

A rough bundle-valued differential form assigns a continuous alternating map to each
tangent fiber, with values in an arbitrary family of real modules equipped with arbitrary
topologies. No regularity in the base point, global trivialization, connection, or fiber norm
is required.
Fixed-coefficient forms are the specialization to the trivial value bundle, and a function
`f : M → F` is the fixed-coefficient `0`-form `RoughForm.ofFunction I f`. A real one-form `α`
has at each point `x` the covector `RoughForm.evalL α x`, and the kernel distribution
`RoughForm.ker α`, `x ↦ ker α_x`.

This is the unbundled section description of differential forms from Lee,
*Introduction to Smooth Manifolds*, second edition, Chapter 14, using Mathlib's
`ContinuousAlternatingMap` carrier.
-/

public section

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A rough degree-`k` form with values in the family `V` of real modules equipped with arbitrary
topologies. -/
abbrev RoughBundleForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] (k : ℕ) : Type _ :=
  (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V x

/-- A rough form with fixed coefficients, the trivial-value-bundle specialization. -/
abbrev RoughForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (k : ℕ) : Type _ :=
  RoughBundleForm I M (Bundle.Trivial M F) k

/-- The `0`-form of a function: at each point, the alternating map of degree zero with value
`f x`. -/
noncomputable def RoughForm.ofFunction (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : M → F) : RoughForm I M F 0 :=
  fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- Evaluation of the `0`-form of a function on the empty tuple of tangent vectors. -/
@[simp]
theorem RoughForm.ofFunction_apply {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : M → F) (x : M) (v : Fin 0 → TangentSpace I x) :
    RoughForm.ofFunction I f x v = f x := (rfl)

/-- The `0`-form of a function at a point is the constant alternating map of degree zero with
value `f x`. -/
theorem RoughForm.ofFunction_apply_eq_constOfIsEmpty {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (f : M → F) (x : M) :
    RoughForm.ofFunction I f x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x) :=
  (rfl)

/-- Every `0`-form is the `0`-form of its values on the empty tuple of tangent vectors. -/
theorem RoughForm.eq_ofFunction {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (φ : RoughForm I M F 0) : φ = RoughForm.ofFunction I fun x ↦ φ x 0 := by
  funext x
  ext v
  rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]

section Kernel

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace RoughForm

end RoughForm

end Kernel

end TauCeti
