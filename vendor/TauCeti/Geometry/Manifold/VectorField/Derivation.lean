/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorField/Derivation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.Regularity
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Derivations of smooth functions are smooth vector fields

Differentiating along a smooth vector field `X` is a derivation `f ↦ (x ↦ df_x (X x))` of the
algebra of smooth scalar functions. On a finite-dimensional, Hausdorff, boundaryless real
manifold every derivation of `C^∞(M, ℝ)` arises this way from a unique smooth vector field. No
continuity of the derivation is assumed: at each point it is a point derivation, hence a tangent
vector, and smoothness of the resulting field is read off from the values of the derivation on
bump-localized coordinate functions.

## Main definitions

* `TauCeti.vectorFieldDerivation`: the derivation of smooth functions given by differentiation
  along a smooth vector field, as a linear map in the vector field.
* `TauCeti.lineDerivation`: on a normed space, differentiation of smooth functions in a fixed
  direction, the derivation of a constant vector field.
* `Derivation.vectorField`: the tangent vector field of a derivation, read pointwise
  through `pointDerivationEquivTangentSpace`.
* `TauCeti.derivationEquivSmoothVectorField`: the `C^∞(M, ℝ)`-linear equivalence between
  derivations of `C^∞(M, ℝ)` and smooth vector fields.

## Main results

* `TauCeti.commute_lineDerivation`: directional derivatives of smooth functions commute.
* `Module.Basis.lineDerivation_smoothCoord`: the partial derivatives along a basis are dual to
  its coordinate functions.
* `Derivation.mvfderiv_vectorField`: the inverse evaluation equation `δ f x = df_x (X x)`.
* `Derivation.contMDiff_vectorField`: the vector field of a derivation is smooth.
* `TauCeti.exists_derivationEquivSmoothVectorField`: derivations of `C^∞(M, ℝ)` are
  `C^∞(M, ℝ)`-linearly equivalent to smooth vector fields, compatibly with the evaluation
  equation.
* `Derivation.vectorField_smul`: multiplying a derivation by a smooth function multiplies
  its vector field pointwise.
* `Derivation.vectorField_lie`: the commutator of derivations corresponds to the manifold
  Lie bracket of vector fields.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Lemma 3.3, p. 16.
-/

public section

open Bundle Filter Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

section VectorFieldDerivation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Differentiation of smooth scalar functions along a smooth vector field `X` is a derivation:
it sends `f` to the smooth function `x ↦ df_x (X x)`. -/
def vectorFieldDerivation :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[𝕜] Derivation 𝕜 C^∞⟮I, M; 𝕜⟯ C^∞⟮I, M; 𝕜⟯ where
  toFun X :=
    Derivation.mk'
      { toFun := fun f ↦
          ⟨fun x ↦ mvfderiv I f x (X x),
            (ContMDiff.contMDiff_mvfderiv_apply f.contMDiff (by simp)).comp X.contMDiff⟩
        map_add' := fun f g ↦ by
          ext x
          -- Unfold the smooth-function wrappers to use linearity of `mvfderiv`.
          change mvfderiv I (⇑f + ⇑g) x (X x) = mvfderiv I f x (X x) + mvfderiv I g x (X x)
          exact congr($(mvfderiv_add
            (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
            (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) (X x))
        map_smul' := fun c f ↦ by
          ext x
          -- Unfold the smooth-function wrappers to use homogeneity of `mvfderiv`.
          change mvfderiv I (c • ⇑f) x (X x) = c • mvfderiv I f x (X x)
          exact congr($(mvfderiv_const_smul_field (I := I) (⇑f) x c) (X x)) }
      fun f g ↦ by
        ext x
        -- Unfold the smooth-function wrappers to use the product rule for `mvfderiv`.
        change mvfderiv I (⇑f * ⇑g) x (X x) =
          f x * mvfderiv I g x (X x) + g x * mvfderiv I f x (X x)
        exact congr($(mvfderiv_mul
          (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
          (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) (X x))
  map_add' X Y := by
    ext f x
    -- Unfold the derivations to the pointwise directional derivatives.
    change mvfderiv I f x ((X + Y) x) = mvfderiv I f x (X x) + mvfderiv I f x (Y x)
    rw [ContMDiffSection.coe_add, Pi.add_apply, map_add]
  map_smul' c X := by
    ext f x
    -- Unfold the derivations to the pointwise directional derivatives.
    change mvfderiv I f x ((c • X) x) = c • mvfderiv I f x (X x)
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, map_smul]

end VectorFieldDerivation

end TauCeti

namespace ContMDiffSection

open TauCeti

section VectorFieldDerivation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The derivation of a smooth vector field differentiates a smooth function along the field. -/
@[simp]
theorem vectorFieldDerivation_apply_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; 𝕜⟯) (x : M) :
    vectorFieldDerivation X f x = mvfderiv I f x (X x) :=
  (rfl)

end VectorFieldDerivation

end ContMDiffSection

namespace TauCeti

section VectorFieldDerivation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The support of the derivative of a smooth function along a smooth vector field lies in the
support of the function. -/
theorem tsupport_vectorFieldDerivation_apply_subset
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; 𝕜⟯) :
    tsupport (vectorFieldDerivation X f) ⊆ tsupport f :=
  tsupport_mvfderiv_apply_subset f (X ·)

end VectorFieldDerivation

section LineDerivation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

variable (𝕜) in
/-- Differentiation of smooth functions on `E` in the direction `v`, `f ↦ (x ↦ df_x v)`, as a
derivation of `C^∞(E)`: the derivation `TauCeti.vectorFieldDerivation` of the constant vector
field `v`. -/
def lineDerivation (v : E) : Derivation 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ :=
  vectorFieldDerivation
    ⟨fun _ ↦ v, contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(𝕜, E) v ∞⟩

@[simp]
theorem lineDerivation_apply_apply (v : E) (f : C^∞⟮𝓘(𝕜, E), E; 𝕜⟯) (x : E) :
    lineDerivation 𝕜 v f x = fderiv 𝕜 f x v :=
  (ContMDiffSection.vectorFieldDerivation_apply_apply _ f x).trans (mvfderiv_eq_fderiv_apply f x v)

/-- The support of a directional derivative lies in the support of the function. -/
theorem tsupport_lineDerivation_apply_subset (v : E) (f : C^∞⟮𝓘(𝕜, E), E; 𝕜⟯) :
    tsupport (lineDerivation 𝕜 v f) ⊆ tsupport f :=
  tsupport_vectorFieldDerivation_apply_subset _ f

/-- Directional derivatives of smooth functions commute, by the symmetry of second
derivatives. -/
theorem commute_lineDerivation {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (v w : E) :
    Commute (lineDerivation 𝕜 v : Module.End 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯) (lineDerivation 𝕜 w) := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_
  have hf : ContDiff 𝕜 ∞ f := f.contMDiff.contDiff
  have hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [mul_apply_eq_comp, Derivation.coeFn_coe, lineDerivation_apply_apply]
  rw [funext (lineDerivation_apply_apply w f), funext (lineDerivation_apply_apply v f),
    fderiv_clm_apply hdf (differentiableAt_const w),
    fderiv_clm_apply hdf (differentiableAt_const v)]
  simp [(hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

end LineDerivation

end TauCeti

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {ι : Type*}
  (b : Module.Basis ι 𝕜 E)

/-- The partial derivatives along a basis are dual to its coordinate functions. -/
theorem lineDerivation_smoothCoord [DecidableEq ι] (i j : ι) :
    TauCeti.lineDerivation 𝕜 (b i) (b.smoothCoord j) = if j = i then 1 else 0 := by
  ext x
  have : fderiv 𝕜 (b.coord j) x = LinearMap.toContinuousLinearMap (b.coord j) :=
    (LinearMap.toContinuousLinearMap (b.coord j)).fderiv
  -- Rewrite the smooth coordinate function to the linear coordinate functional.
  rw [TauCeti.lineDerivation_apply_apply, show ⇑(b.smoothCoord j) = b.coord j from
    funext (b.smoothCoord_apply j), this, LinearMap.coe_toContinuousLinearMap', coord_apply,
    repr_self]
  split_ifs with h <;> simp [h]

end Module.Basis

section DerivationVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

namespace Derivation

open TauCeti

end Derivation

namespace ContMDiffSection

open TauCeti

end ContMDiffSection

namespace TauCeti

end TauCeti

namespace TauCeti

end TauCeti

namespace Derivation

open TauCeti

end Derivation

namespace ContMDiffSection

open TauCeti

end ContMDiffSection

end DerivationVectorField
