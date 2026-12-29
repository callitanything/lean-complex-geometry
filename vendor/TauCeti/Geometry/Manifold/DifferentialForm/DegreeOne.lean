/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/DegreeOne.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

/-!
# Degree-one forms as sections of the bundle of fibrewise linear maps

A degree-one form with values in a vector bundle `V` assigns to each point an alternating map of
one tangent vector. Mathlib's `ContinuousAlternatingMap.ofSubsingleton` identifies these with
continuous linear maps `TangentSpace I x →L[ℝ] V x`, which are the fibres of the smooth bundle of
fibrewise linear maps. This file shows that the identification preserves regularity, and packages
it as a linear equivalence between smooth `V`-valued one-forms and smooth sections of that bundle.

For the trivial bundle `V = Bundle.Trivial M ℝ` the bundle of fibrewise linear maps is the
cotangent bundle `TauCeti.CotangentBundle I M`, so smooth real one-forms are exactly smooth
sections of the cotangent bundle. This is the comparison used to treat a covector field, such as
the tautological one-form of a cotangent bundle, as a differential form to which the exterior
derivative applies.

## Main declarations

* `TauCeti.mdifferentiableAt_ofSubsingleton_iff`: a family of linear maps is differentiable
  at a point as a section of the linear-map bundle exactly when its degree-one form is.
* `TauCeti.contMDiffAt_ofSubsingleton_iff`, `TauCeti.isSmoothBundleForm_ofSubsingleton_iff`: a
  family of linear maps has `C^n` graph in the linear-map bundle, at a point or everywhere, exactly
  when the corresponding degree-one form does. More generally, a family of linear maps along a map
  `b : N → M` is `C^n` exactly when its family of degree-one forms is
  (`TauCeti.contMDiffAt_sectionAlong_ofSubsingleton_iff`).
* `TauCeti.RoughForm.contMDiffAt_evalL_iff`: the covectors of a real one-form are `C^n` at a point
  as a section of the cotangent bundle exactly when the form is.
* `TauCeti.SmoothBundleForm.degreeOneEquiv`: the linear equivalence between smooth degree-one
  forms and smooth sections of the bundle of fibrewise linear maps.
* `TauCeti.SmoothBundleForm.tangentIdentity`: the tangent-valued one-form sending a tangent
  vector to itself.
* `TauCeti.isSmoothForm_ofSubsingleton_iff`, `TauCeti.SmoothForm.degreeOneEquiv`: the same
  statements for fixed-coefficient forms. For `F = ℝ` the bundle of fibrewise linear maps is
  `TauCeti.CotangentBundle I M`, so these identify smooth real one-forms with smooth sections of
  the cotangent bundle.
* `TauCeti.SmoothForm.contMDiffAt_apply_vectorField`,
  `TauCeti.SmoothForm.contMDiff_apply_vectorField`: a smooth real one-form evaluated on a vector
  field that is `C^n` at a point (resp. everywhere) is `C^n` there.
* `TauCeti.SmoothForm.degreeOneEquiv_apply_inj`: a smooth one-form at `x` is determined by its
  section at `x`.
* `TauCeti.SmoothForm.degreeOneEquiv_mpullback_apply`,
  `TauCeti.SmoothForm.degreeOneEquiv_mpullback`: the section of a pulled-back one-form evaluates a
  tangent vector through the differential of the map, so it is the original section composed with
  the differential.
* `TauCeti.isLocalFrameOn_degreeOneEquiv_iff`: real one-forms are a frame of the cotangent bundle
  on a set exactly when their values are a basis of every cotangent space over it.
* `ContMDiffAt.contMDiffAt_mextDeriv_ofFunction`: the differential of a function that is `C^(n+1)`
  at a point is a `C^n` degree-one form there, on a `C¹` manifold.
* `TauCeti.SmoothForm.degreeOneEquiv_mextDerivₗ`: the section of the exterior derivative `df` of a
  smooth function is its manifold derivative.
* `ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv_uncurry`,
  `ContMDiff.contMDiff_totalSpaceMk_mvfderiv_uncurry`: the differentials of a family of functions
  which is jointly `C^(n+1)` at a point (resp. everywhere) are jointly `C^n` there.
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

section OnceDifferentiable

variable [IsManifold I 1 M]

/-- A family of fibrewise linear maps along a map `b : N → M` is `C^n` at `m₀` as a section of the
bundle of linear maps `TangentSpace I x →L[ℝ] V x` along `b` exactly when the family of degree-one
forms it defines is `C^n` at `m₀` along `b`. -/
theorem contMDiffAt_sectionAlong_ofSubsingleton_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M}
    {α : (m : N) → TangentSpace I (b m) →L[ℝ] V (b m)} {m₀ : N} :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n (fun m ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] V x) (b m)
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I (b m)) (V (b m)) (0 : Fin 1)
            (α m))) m₀ ↔
      ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun m ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] V x) (b m) (α m)) m₀ := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (ι := Fin 1) 0).toContinuousLinearEquiv
  rw [contMDiffAt_continuousAlternatingMap_bundle, contMDiffAt_hom_bundle]
  refine and_congr Iff.rfl ?_
  simp only [ContinuousAlternatingMap.inCoordinates_ofSubsingleton]
  refine ⟨fun h ↦ ?_, fun h ↦ L.contDiff.comp_contMDiffAt h⟩
  exact (L.symm.contDiff.comp_contMDiffAt h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [L])

/-- A family of fibrewise linear maps is `C^n` at `x₀` as a section of the bundle of linear maps
`TangentSpace I x →L[ℝ] V x` exactly when the degree-one form it defines is `C^n` at `x₀`. -/
theorem contMDiffAt_ofSubsingleton_iff {n : WithTop ℕ∞}
    {α : (x : M) → TangentSpace I x →L[ℝ] V x} {x₀ : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n (fun x ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) x
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) (0 : Fin 1) (α x)))
        x₀ ↔
      ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x))
        x₀ :=
  contMDiffAt_sectionAlong_ofSubsingleton_iff (b := id)

/-- A family of fibrewise linear maps is a `C^n` section of the bundle of linear maps
`TangentSpace I x →L[ℝ] V x` exactly when the degree-one form it defines is `C^n`. -/
theorem isSmoothBundleForm_ofSubsingleton_iff {n : WithTop ℕ∞}
    {α : (x : M) → TangentSpace I x →L[ℝ] V x} :
    IsSmoothBundleForm I F V n (fun x ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) (0 : Fin 1) (α x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x)) := by
  rw [isSmoothBundleForm_def]
  exact forall_congr' fun _ ↦ contMDiffAt_ofSubsingleton_iff

namespace SmoothBundleForm

/-- Smooth `V`-valued degree-one forms are smooth sections of the bundle of fibrewise linear maps
`TangentSpace I x →L[ℝ] V x`, through `ContinuousAlternatingMap.ofSubsingleton` on each fibre. -/
def degreeOneEquiv :
    SmoothBundleForm I F V 1 ≃ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] V x) where
  toFun φ :=
    ⟨fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) 0).symm (φ.val x),
      isSmoothBundleForm_ofSubsingleton_iff.mp (by simpa using mem_smoothBundleForms.mp φ.property)⟩
  invFun s :=
    ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) 0 (s x),
      mem_smoothBundleForms.mpr (isSmoothBundleForm_ofSubsingleton_iff.mpr s.contMDiff)⟩
  map_add' φ ψ := by
    ext x v
    simp
  map_smul' c φ := by
    ext x v
    simp
  left_inv φ := by
    apply Subtype.ext
    ext x v
    simp
  right_inv s := by
    ext x v
    simp

end SmoothBundleForm

end OnceDifferentiable

section OnceDifferentiable

variable [IsManifold I 1 M]

namespace SmoothForm

/-- Smooth `F`-valued one-forms are smooth sections of the bundle of linear maps
`TangentSpace I x →L[ℝ] F`, through `ContinuousAlternatingMap.ofSubsingleton` on each fibre. For
`F = ℝ` these are the smooth sections of `TauCeti.CotangentBundle I M`. This is
`SmoothBundleForm.degreeOneEquiv` for the trivial bundle `Bundle.Trivial M F`. -/
def degreeOneEquiv :
    SmoothForm I M F 1 ≃ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F) :=
  SmoothBundleForm.degreeOneEquiv (V := Bundle.Trivial M F)

/-- The section of a smooth one-form evaluates a tangent vector as the form does. -/
theorem degreeOneEquiv_apply_apply (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    degreeOneEquiv φ x v = φ.val x (fun _ ↦ v) :=
  (rfl)

/-- The section of a smooth one-form evaluates a tangent vector `v` as the form evaluates the
one-element family `![v]`. -/
@[simp]
theorem degreeOneEquiv_apply_apply_vec (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    degreeOneEquiv φ x v = φ.val x ![v] := by
  rw [degreeOneEquiv_apply_apply, Matrix.vec_single_eq_const]

end SmoothForm

end OnceDifferentiable

section Coframe

variable [IsManifold I 1 M] {ι : Type*}

end Coframe

namespace SmoothForm

variable [IsManifold I 2 M]

/-- The section of the exterior derivative `df` of a smooth function is its differential: at each
point it is the manifold derivative of the function. -/
@[simp]
theorem degreeOneEquiv_mextDerivₗ (f : SmoothForm I M F 0) (x : M) :
    degreeOneEquiv (mextDerivₗ I 0 f) x = mvfderiv I (fun y ↦ f.val y 0) x := by
  ext v
  rw [degreeOneEquiv_apply_apply_vec, mextDerivₗ_zero_apply]

end SmoothForm

end TauCeti
