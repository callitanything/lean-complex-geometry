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
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.FiberBundle.Separation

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

private lemma smoothSection_zero [IsManifold I 1 M] :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞)
      (0 : RoughBundleForm I M V k) := by
  exact contMDiff_zeroSection ℝ (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)

private lemma smoothSection_add [IsManifold I 1 M]
    {φ ψ : RoughBundleForm I M V k}
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ)
    (hψ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) ψ) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) (φ + ψ) := by
  let sφ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨φ, hφ⟩
  let sψ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨ψ, hψ⟩
  rw [isSmoothBundleForm_def]
  convert (sφ + sψ).contMDiff using 1

private lemma smoothSection_smul [IsManifold I 1 M] (c : ℝ)
    {φ : RoughBundleForm I M V k}
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) (c • φ) := by
  let sφ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨φ, hφ⟩
  rw [isSmoothBundleForm_def]
  convert (c • sφ).contMDiff using 1

/-- The submodule of smooth `V`-valued rough `k`-forms. -/
def smoothBundleForms (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] (k : ℕ) :
    Submodule ℝ (RoughBundleForm I M V k) where
  carrier := {φ | IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ}
  zero_mem' := smoothSection_zero (I := I) (V := V) (k := k)
  add_mem' := fun hφ hψ ↦ smoothSection_add (I := I) (V := V) (k := k) hφ hψ
  smul_mem' := fun c _φ hφ ↦ smoothSection_smul (I := I) (V := V) (k := k) c hφ

/-- Membership in `smoothBundleForms` is exactly smoothness of the corresponding section. -/
@[simp] theorem mem_smoothBundleForms [IsManifold I 1 M] {φ : RoughBundleForm I M V k} :
    φ ∈ smoothBundleForms (I := I) F V k ↔
      IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ :=
  Iff.rfl

/-- A smooth bundle-valued differential `k`-form. -/
abbrev SmoothBundleForm (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] (k : ℕ) : Type _ :=
  ↥(smoothBundleForms (I := I) F V k)

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- Two smooth bundle-valued forms are equal when they agree on every tangent tuple. -/
-- The proof uses Mathlib's `ContinuousAlternatingMap.ext` for the underlying alternating maps.
@[ext]
theorem ext {φ ψ : SmoothBundleForm I F V k}
    (h : ∀ x v, φ.val x v = ψ.val x v) : φ = ψ := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact h x v

/-- The smooth section underlying a smooth bundle-valued differential form. -/
def toContMDiffSection (φ : SmoothBundleForm I F V k) :
    ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
  ⟨φ.val, φ.property⟩

/-- Reconstruct a smooth bundle-valued form from its smooth section. -/
def ofContMDiffSection
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    SmoothBundleForm I F V k :=
  ⟨s, s.contMDiff⟩

/-- The rough form underlying the form of a smooth section is the section. -/
@[simp]
theorem coe_ofContMDiffSection
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    ((ofContMDiffSection s : SmoothBundleForm I F V k) : RoughBundleForm I M V k) = ⇑s :=
  (rfl)

/-- Reconstructing forms from smooth sections preserves addition. -/
@[simp]
theorem ofContMDiffSection_add
    (s t : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    ofContMDiffSection (s + t) = ofContMDiffSection s + ofContMDiffSection t :=
  Subtype.ext (by simp)

/-- Reconstructing forms from smooth sections preserves scalar multiplication. -/
@[simp]
theorem ofContMDiffSection_smul (c : ℝ)
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    ofContMDiffSection (c • s) = c • ofContMDiffSection s :=
  Subtype.ext (by simp)

@[simp]
theorem toContMDiffSection_apply (φ : SmoothBundleForm I F V k) (x : M) :
    φ.toContMDiffSection x = φ.val x :=
  by
    simp only [toContMDiffSection]
    rfl

/-- The section view and reconstruction are mutual inverses on forms. -/
@[simp]
theorem ofContMDiffSection_toContMDiffSection (φ : SmoothBundleForm I F V k) :
    ofContMDiffSection φ.toContMDiffSection = φ := by
  apply Subtype.ext
  rfl

/-- The section view and reconstruction are mutual inverses on sections. -/
@[simp]
theorem toContMDiffSection_ofContMDiffSection
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    (ofContMDiffSection s).toContMDiffSection = s := by
  apply ContMDiffSection.ext
  intro x
  rfl

/-- The section view determines a smooth bundle-valued form uniquely. -/
theorem toContMDiffSection_injective :
    Function.Injective
      (toContMDiffSection : SmoothBundleForm I F V k →
        ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
          (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) := by
  exact Function.LeftInverse.injective ofContMDiffSection_toContMDiffSection

@[simp]
theorem add_toContMDiffSection (φ ψ : SmoothBundleForm I F V k) :
    (φ + ψ).toContMDiffSection = φ.toContMDiffSection + ψ.toContMDiffSection :=
  by
    apply ContMDiffSection.ext
    intro x
    rfl

@[simp]
theorem smul_toContMDiffSection (c : ℝ) (φ : SmoothBundleForm I F V k) :
    (c • φ).toContMDiffSection = c • φ.toContMDiffSection :=
  by
    apply ContMDiffSection.ext
    intro x
    rfl

end SmoothBundleForm

section Equiv

/-- The `ℝ`-linear equivalence between smooth bundle-valued differential forms and smooth sections
of the alternating tangent bundle. -/
def SmoothBundleForm.toContMDiffSectionEquiv {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I 1 M]
    (k : ℕ) :
    SmoothBundleForm I F V k ≃ₗ[ℝ]
      ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) where
  toFun := SmoothBundleForm.toContMDiffSection
  invFun := SmoothBundleForm.ofContMDiffSection
  map_add' := SmoothBundleForm.add_toContMDiffSection
  map_smul' := SmoothBundleForm.smul_toContMDiffSection
  left_inv := SmoothBundleForm.ofContMDiffSection_toContMDiffSection
  right_inv := SmoothBundleForm.toContMDiffSection_ofContMDiffSection

/-- Evaluating `SmoothBundleForm.toContMDiffSectionEquiv` gives `toContMDiffSection`. -/
@[simp]
theorem SmoothBundleForm.toContMDiffSectionEquiv_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I 1 M]
    {k : ℕ} (φ : SmoothBundleForm I F V k) :
    SmoothBundleForm.toContMDiffSectionEquiv I F V k φ = φ.toContMDiffSection := (rfl)

/-- Evaluating the inverse of `SmoothBundleForm.toContMDiffSectionEquiv` gives
`ofContMDiffSection`. -/
@[simp]
theorem SmoothBundleForm.toContMDiffSectionEquiv_symm_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I 1 M]
    {k : ℕ} (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)) :
    (SmoothBundleForm.toContMDiffSectionEquiv I F V k).symm s =
      SmoothBundleForm.ofContMDiffSection s := (rfl)

end Equiv

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/- The generic evaluation API follows Mathlib's
`Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap` declarations
`ContinuousAlternatingMap.map_eq_zero_of_eq`, `ContinuousAlternatingMap.map_swap`,
`ContinuousAlternatingMap.ext`, and `ContMDiff.continuousAlternatingMap_bundle_apply`; its
algebraic laws use `Mathlib.LinearAlgebra.Alternating.Basic`. -/
/-- Evaluation of a smooth bundle-valued two-form on an ordered pair of tangent vectors returns
the value in the fibre over the base point. -/
def eval₂ (φ : SmoothBundleForm I F V 2) (x : M) (v w : TangentSpace I x) : V x :=
  φ.val x ![v, w]

@[simp]
theorem eval₂_apply (φ : SmoothBundleForm I F V 2) (x : M)
    (v w : TangentSpace I x) :
    φ.eval₂ x v w = φ.val x ![v, w] :=
  by simp [eval₂]

section Evaluation

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Evaluating a smooth bundle-valued two-form on two tangent fields along a map, both `C^n` at
`y₀`, is `C^n` at `y₀`. -/
theorem contMDiffAt_eval₂ {n : WithTop ℕ∞} [ENat.LEInfty n]
    (φ : SmoothBundleForm I F V 2) {b : N → M}
    {U W : ∀ y : N, TangentSpace I (b y)} {y₀ : N}
    (hU : ContMDiffAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (b y) (U y)) y₀)
    (hW : ContMDiffAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (b y) (W y)) y₀) :
    ContMDiffAt I' (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (φ.eval₂ (b y) (U y) (W y))) y₀ := by
  have hb : ContMDiffAt I' I n b y₀ := (contMDiff_proj (TangentSpace I)).contMDiffAt.comp y₀ hU
  have hφ := ((φ.toContMDiffSection.contMDiff.of_le ENat.LEInfty.out) (b y₀)).comp y₀ hb
  have hφ' : ContMDiffAt I' (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F)
        (E := fun x ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x) (b y)
        (φ.toContMDiffSection (b y))) y₀ := by
    convert hφ using 1
    funext y
    rfl
  have happly := ContMDiffAt.continuousAlternatingMap_bundle_apply
    (b := b) (v := fun i ↦ ![U, W] i) hφ'
    (fun i ↦ by
      fin_cases i
      · exact hU
      · exact hW)
  convert happly using 1
  funext y
  congr 1
  simp only [eval₂, SmoothBundleForm.toContMDiffSection_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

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

/-- Addition preserves regularity of the actual fixed-coefficient bundle sections. -/
theorem IsSmoothForm.add [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ ψ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (hψ : IsSmoothForm I n ψ) :
    IsSmoothForm I n (φ + ψ) := by
  rw [isSmoothForm_def]
  exact hφ.contMDiff.add_section hψ.contMDiff

/-- The zero differential form has every section regularity. -/
theorem IsSmoothForm.zero [IsManifold I 1 M] (n : WithTop ℕ∞) :
    IsSmoothForm I n (0 : RoughForm I M F k) := by
  rw [isSmoothForm_def]
  exact contMDiff_zeroSection ℝ (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F)

/-- Finite sums preserve section regularity of differential forms. -/
theorem IsSmoothForm.sum [IsManifold I 1 M] {n : WithTop ℕ∞} {ι : Type*}
    (φ : ι → RoughForm I M F k) (s : Finset ι) (hφ : ∀ i ∈ s, IsSmoothForm I n (φ i)) :
    IsSmoothForm I n (∑ i ∈ s, φ i) := by
  rw [isSmoothForm_def]
  simpa only [Finset.sum_apply] using
    ContMDiff.sum_section (fun i hi ↦ (hφ i hi).contMDiff)

/-- Negation preserves regularity of the actual fixed-coefficient bundle section. -/
theorem IsSmoothForm.neg [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) : IsSmoothForm I n (-φ) := by
  rw [isSmoothForm_def]
  exact hφ.contMDiff.neg_section

/-- Constant scalar multiplication preserves regularity of the actual bundle section. -/
theorem IsSmoothForm.smul [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (c : ℝ) :
    IsSmoothForm I n (c • φ) := by
  rw [isSmoothForm_def]
  exact hφ.contMDiff.const_smul_section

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

/-- **Smoothness of a form read in tangent trivializations**: for a finite-dimensional model
space, a form is `C^n` exactly when, near each point `x`, its values on the frame
`e.symmL y ∘ v` of the tangent trivialization `e` at `x`, for each fixed tuple `v` of model
vectors, are `C^n` at `x`. -/
theorem isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply [IsManifold I 1 M]
    [FiniteDimensional ℝ E]
    {n : WithTop ℕ∞} {φ : RoughForm I M F k} :
    IsSmoothForm I n φ ↔ ∀ (x : M) (v : Fin k → E), ContMDiffAt I 𝓘(ℝ, F) n
      (fun y ↦ φ y ((trivializationAt E (TangentSpace I) x).symmL ℝ y ∘ v)) x := by
  rw [isSmoothForm_def]
  refine forall_congr' fun x ↦ ?_
  simp only [contMDiffAt_section_iff,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    contMDiffAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- A smooth fixed-coefficient rough form lies in the smooth bundle-form submodule. -/
theorem IsSmoothForm.mem_smoothBundleForms [IsManifold I 1 M] {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I ∞ φ) : φ ∈ smoothBundleForms I F (Bundle.Trivial M F) k :=
  TauCeti.mem_smoothBundleForms.mpr
    ((isSmoothBundleForm_def ∞ φ).mpr ((isSmoothForm_def ∞ φ).mp hφ))

/-- A smooth fixed-coefficient differential `k`-form. -/
abbrev SmoothForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) : Type _ :=
  SmoothBundleForm I F (Bundle.Trivial M F) k

namespace SmoothForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- The underlying rough form of a smooth form is a smooth bundle section. -/
theorem isSmoothBundleForm (φ : SmoothForm I M F k) :
    IsSmoothBundleForm (I := I) (F := F) (V := Bundle.Trivial M F) (n := ∞) φ.val :=
  mem_smoothBundleForms.mp φ.property

/-- The section underlying a smooth form is smooth. -/
theorem contMDiff (φ : SmoothForm I M F k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ.val x)) :=
  (isSmoothBundleForm_def ∞ φ.val).mp φ.isSmoothBundleForm

/-- The underlying rough form of a smooth form is a smooth fixed-coefficient form. -/
theorem isSmoothForm (φ : SmoothForm I M F k) : IsSmoothForm I ∞ φ.val :=
  (isSmoothForm_def ∞ φ.val).mpr φ.contMDiff

/-- Evaluating a smooth form after transporting its degree across an equality. -/
theorem cast_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (h : n = m) (α : SmoothForm I M F n) (x : M)
    (v : Fin m → TangentSpace I x) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h α :
      RoughForm I M F m) x v = α.val x (v ∘ Fin.cast h) := by
  cases h
  rfl

/-- The section underlying a smooth form is differentiable at every point. -/
theorem mdifferentiableAt (φ : SmoothForm I M F k) (x : M) :
    MDiffAt (fun x ↦
      (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ.val x) :
        TotalSpace (E [⋀^Fin k]→L[ℝ] F)
          (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Bundle.Trivial M F x))) x :=
  φ.contMDiff.mdifferentiableAt (by simp)

/-- The smooth section underlying a fixed-coefficient smooth form. -/
def toContMDiffSection {k : ℕ} (φ : SmoothForm I M F k) :
    ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) :=
  SmoothBundleForm.toContMDiffSection φ

/-- Reconstruct a fixed-coefficient smooth form from its smooth section. -/
def ofContMDiffSection {k : ℕ}
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F)) :
    SmoothForm I M F k :=
  SmoothBundleForm.ofContMDiffSection s

@[simp]
theorem toContMDiffSection_apply {k : ℕ} (φ : SmoothForm I M F k) (x : M) :
    φ.toContMDiffSection x = φ.val x :=
  by
    exact SmoothBundleForm.toContMDiffSection_apply φ x

/-- The section view and reconstruction are mutual inverses on sections. -/
@[simp]
theorem toContMDiffSection_ofContMDiffSection {k : ℕ}
    (s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F)) :
    (ofContMDiffSection s).toContMDiffSection = s :=
  SmoothBundleForm.toContMDiffSection_ofContMDiffSection s

@[simp]
theorem add_toContMDiffSection {k : ℕ} (φ ψ : SmoothForm I M F k) :
    (φ + ψ).toContMDiffSection = φ.toContMDiffSection + ψ.toContMDiffSection := by
  exact SmoothBundleForm.add_toContMDiffSection φ ψ

@[simp]
theorem smul_toContMDiffSection {k : ℕ} (c : ℝ) (φ : SmoothForm I M F k) :
    (c • φ).toContMDiffSection = c • φ.toContMDiffSection := by
  exact SmoothBundleForm.smul_toContMDiffSection c φ

end SmoothForm

namespace SmoothForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- Multiplication of smooth forms by a smooth real function, as a real-linear map. -/
def funSMulₗ {k : ℕ} (g : C^∞⟮I, M; ℝ⟯) : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨fun x ↦ g x • φ.val x, (φ.isSmoothForm.fun_smul g.contMDiff).mem_smoothBundleForms⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ smul_add (g x) (φ.val x) (ψ.val x)
  map_smul' c φ := Subtype.ext <| funext fun x ↦ smul_comm (g x) c (φ.val x)

/-- The rough form underlying the product of a smooth form with a smooth function is the
pointwise product. -/
@[simp]
theorem coe_funSMulₗ {k : ℕ} (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M F k) :
    (funSMulₗ g φ : RoughForm I M F k) = fun x ↦ g x • φ.val x :=
  (rfl)

/-- Multiplying a smooth section of the bundle of `F`-valued `k`-forms by a smooth function
multiplies the corresponding smooth form by it. -/
@[simp]
theorem _root_.TauCeti.SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ
    (g : C^∞⟮I, M; ℝ⟯)
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x⟯) :
    (SmoothBundleForm.ofContMDiffSection (g • s) : SmoothForm I M F k) =
      funSMulₗ g (SmoothBundleForm.ofContMDiffSection s) :=
  Subtype.ext <| funext fun x ↦ by
    rw [SmoothBundleForm.coe_ofContMDiffSection, coe_funSMulₗ,
      SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.smul_apply]

/-- A smooth form whose degree exceeds the dimension of the model space vanishes. -/
theorem eq_zero_of_finrank_lt [FiniteDimensional ℝ E] (h : Module.finrank ℝ E < k)
    (φ : SmoothForm I M F k) : φ = 0 :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.eq_zero_of_finrank_lt (φ.val x)
    (by rwa [Fintype.card_fin])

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
