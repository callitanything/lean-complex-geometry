/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Smooth.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.FiberBundle.Separation
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Smooth bundle-valued differential forms

This file packages smooth sections of the bundle of alternating maps on tangent fibres.  The
underlying rough form remains an unbundled dependent function, while `IsSmoothBundleForm` records
that its graph is a smooth section of the alternating bundle.  The corresponding `Submodule`
provides the bundled carrier `SmoothBundleForm`; fixed coefficients are the `SmoothForm`
specialization.  These carriers are the input for smooth wedge products and pullbacks.

The degree-two evaluation API below evaluates forms on ordered pairs and exposes real-valued fibres
as alternating bilinear forms.

In the trivialization at any point, the fiber coordinate of a form at `y` is the form pulled back
along the inverse tangent trivialization at `y`
(`FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd`),
with no chart-domain hypothesis. Hence a form is `C^n` exactly when its values on the frames of
these trivializations are (`TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply`).

Smoothness is expressed through the total-space charts of the topological alternating bundle.  The
module operations use Mathlib's smooth-section API, so this carrier does not require a chosen
trivialization or a global smooth alternating-bundle instance.

The fixed-coefficient section and degree-two evaluation adapters generalize the corresponding
declarations in `TauCeti.Geometry.Manifold.TwoForm.Basic`.

For degree two, use the ordered-pair evaluation to obtain the value in the fibre over a point.
The accompanying API provides alternation, extensionality, and `C^n` smoothness after applying
the form to `C^n` tangent fields; the fixed-coefficient section exposes the same operations in a
trivial bundle. On a Hausdorff manifold, two smooth forms agreeing on a dense set are equal
(`TauCeti.SmoothBundleForm.eq_of_forall_mem_dense`).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {k : ℕ}

/-- A rough bundle-valued form has `C^n` regularity when its graph is a `C^n` section of the
alternating bundle with fibres `TangentSpace I x [⋀^Fin k]→L[ℝ] V x`; `n = ∞` gives smoothness. -/
def IsSmoothBundleForm (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] (n : WithTop ℕ∞) (φ : RoughBundleForm I M V k) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x))

/-- The defining characterization of `IsSmoothBundleForm`. -/
theorem isSmoothBundleForm_def [IsManifold I 1 M] (n : WithTop ℕ∞)
    (φ : RoughBundleForm I M V k) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) n φ ↔
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  Iff.rfl

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

end SmoothBundleForm

section Equiv

end Equiv

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/- The generic evaluation API follows Mathlib's
`Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap` declarations
`ContinuousAlternatingMap.map_eq_zero_of_eq`, `ContinuousAlternatingMap.map_swap`,
`ContinuousAlternatingMap.ext`, and `ContMDiff.continuousAlternatingMap_bundle_apply`; its
algebraic laws use `Mathlib.LinearAlgebra.Alternating.Basic`. -/

section Evaluation

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

end Evaluation

end SmoothBundleForm

section FixedCoefficients

/-- A fixed-coefficient rough form is `C^n` when it is a `C^n` section of the existing
alternating tangent bundle. Degree and coefficient space are inferred from the form. -/
def IsSmoothForm (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (n : WithTop ℕ∞) (φ : RoughForm I M F k) : Prop :=
  IsSmoothBundleForm (I := I) (F := F) (V := Bundle.Trivial M F) (k := k) n φ

/-- The fixed-coefficient regularity predicate is the existing section regularity predicate. -/
theorem isSmoothForm_def [IsManifold I 1 M] (n : WithTop ℕ∞) (φ : RoughForm I M F k) :
    IsSmoothForm I n φ ↔
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  Iff.rfl

/-- A regular fixed-coefficient form is a regular section of the alternating bundle. -/
theorem IsSmoothForm.contMDiff [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  (isSmoothForm_def n φ).mp hφ

/-- Finite sums preserve section regularity of differential forms. -/
theorem IsSmoothForm.sum [IsManifold I 1 M] {n : WithTop ℕ∞} {ι : Type*}
    (φ : ι → RoughForm I M F k) (s : Finset ι) (hφ : ∀ i ∈ s, IsSmoothForm I n (φ i)) :
    IsSmoothForm I n (∑ i ∈ s, φ i) := by
  rw [isSmoothForm_def]
  simpa only [Finset.sum_apply] using
    ContMDiff.sum_section (fun i hi ↦ (hφ i hi).contMDiff)

/-- Multiplication by a scalar `C^n` function preserves the regularity of a rough form. -/
theorem IsSmoothForm.fun_smul [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) n f) : IsSmoothForm I n (fun x ↦ f x • φ x) := by
  rw [isSmoothForm_def]
  exact hf.smul_section hφ.contMDiff

/-- A `C^n` form is `C^m` for every `m ≤ n`. -/
theorem IsSmoothForm.of_le [IsManifold I 1 M] {m n : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) (hmn : m ≤ n) : IsSmoothForm I m φ :=
  (isSmoothForm_def m φ).mpr (hφ.contMDiff.of_le hmn)

namespace SmoothForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

end SmoothForm

namespace SmoothForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

section Evaluation

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

end Evaluation

section SectionView

variable {k : ℕ}

end SectionView

end SmoothForm

end FixedCoefficients

end TauCeti

end
