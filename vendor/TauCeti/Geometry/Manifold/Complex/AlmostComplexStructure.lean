/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/AlmostComplexStructure.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Chart
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.VectorBundle.Section

/-!
# The almost complex structure of a complex manifold

A complex manifold `M` modelled on `𝓘(ℂ, E)` is, with the same charts, a real manifold modelled on
`𝓘(ℝ, E)` (`TauCeti.ComplexManifold.isManifold_real`). Its tangent spaces are the complex vector
space `E`, and multiplication by `i` on them is a smooth almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M` of the underlying real manifold: in
the tangent coordinates of any two holomorphic charts it is multiplication by `i` again, because
the derivatives of holomorphic coordinate changes are complex linear.

This is the almost complex structure through which the type decomposition of complex-valued forms
and the operators `∂` and `∂bar` of `TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic`
apply to complex manifolds. Two properties tie it to the complex structure:

* a map between complex manifolds is pseudoholomorphic for these structures exactly when it is
  holomorphic, within a set at a point, at a point, on a set, or everywhere; that is, a map is
  holomorphic exactly when its real differential is complex linear;
* the structure is integrable: its Nijenhuis tensor vanishes. In a holomorphic chart it is the
  constant structure given by multiplication by `i`, and the Nijenhuis expression of a constant
  structure on a vector space vanishes identically.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`: the almost complex structure of a
  complex manifold.
* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply`,
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace`,
  `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply`: it acts on each
  tangent space as multiplication by `i`.
* `SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold`:
  on a Riemann surface with its canonical orientation, every frame `(e, i e)` is positive.
* `TauCeti.SmoothAlmostComplexStructure.inTangentCoordinates_ofComplexManifold`: it is
  multiplication by `i` in the tangent coordinates of any chart.
* `TauCeti.SmoothAlmostComplexStructure.continuousLinearMapAt_trivializationAt_ofComplexManifold`:
  the tangent trivialization at a chart centre reads the almost complex structure as `i`.
* `TauCeti.SmoothAlmostComplexStructure.inChart_ofComplexManifold_self`: on a complex normed
  space, its chart expression is constantly multiplication by `i`.
* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth`: on a
  finite-dimensional complex normed space, it is the constant structure made from
  `AlmostComplexStructure.ofComplexModule`.
* `TauCeti.isPseudoholomorphicAt_ofComplexManifold_iff` and its variants within a set, on a set
  and everywhere: pseudoholomorphic maps between complex manifolds are the holomorphic maps.
* `TauCeti.IsPseudoholomorphicOn.differentiableOn_comp`: a composition of pseudoholomorphic maps
  between complex normed spaces through an almost complex manifold is complex differentiable.
* `MDifferentiableOn.differentiableOn_symm_trans_of_isPseudoholomorphicAt`: pseudoholomorphic
  charts with real differentiable inverses have holomorphic transitions. This generalizes
  `IsIsothermalChart.differentiableOn_symm_trans` from `Complex/Isothermal.lean`, using
  `OpenPartialHomeomorph.MDifferentiable.isPseudoholomorphicAt_symm` and the composition lemma.
* `TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val`,
  `TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion`: inclusions of open subsets are
  pseudoholomorphic.
* `TauCeti.isPseudoholomorphic_equivRealProdCLM`,
  `TauCeti.isPseudoholomorphic_equivRealProdCLM_symm`: the identification of `ℂ` with the
  standard complex line `ℝ × ℝ` and its inverse are pseudoholomorphic.
* `TauCeti.isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp`: a map `w` to the
  standard complex line `ℝ × ℝ` is pseudoholomorphic exactly when `w₁ + i w₂` is holomorphic.
* `TauCeti.mfderiv_symm_apply_I_of_mem_maximalAtlas`: for a holomorphic chart of a complex curve,
  the coordinate vector `∂ₜ` is `j ∂ₛ`.
* `TauCeti.mfderiv_symm_comp_apply_stdComplexLineImag_of_mem_maximalAtlas`: the inverse of a
  holomorphic chart of a complex curve, read on `ℝ × ℝ`, solves `∂ₜu = j ∂ₛu`.
* `MDifferentiableAt.mfderiv_ofComplexManifold_apply`: the real differential of a holomorphic map
  commutes with the almost complex structures.
* `MDifferentiableAt.det_mfderiv_nonneg`: holomorphic maps between Riemann surfaces have
  nonnegative real Jacobian.
* `TauCeti.det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp`: a self-map of a Riemann
  surface reading in a chart as a plane map of nonnegative Jacobian has nonnegative Jacobian.
* `TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply`: a real differentiable complex
  valued function is holomorphic at a point exactly when its real differential is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold`: the almost complex structure
  of a complex manifold is integrable.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry*, Volume II,
  Chapter IX, Section 2.
-/

public section

open Bundle FiberBundle Set Filter VectorField
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SmoothAlmostComplexStructure

/-- The real tangent coordinate changes of a complex manifold commute with multiplication by `i`:
they are complex linear (`ModelWithCorners.tangentCoordChange_smul`). -/
private theorem tangentCoordChange_I_smul {x y z : M}
    (h : z ∈ (chartAt E x).source ∩ (chartAt E y).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) x y z (Complex.I • v) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x y z v := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    𝓘(ℂ, E).tangentCoordChange_smul ℝ h Complex.I v

variable (E M) in
/-- The almost complex structure of a complex manifold `M` modelled on `𝓘(ℂ, E)`, as a smooth
almost complex structure of the underlying real manifold modelled on `𝓘(ℝ, E)`: on every tangent
space, which is `E`, it is multiplication by `i` (`ofComplexManifold_apply`). -/
def ofComplexManifold : SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  -- The real tangent coordinate changes are complex linear.
  ofTangentCoordChangeISMul 𝓘(ℝ, E) M tangentCoordChange_I_smul

/-- The almost complex structure of a complex manifold is multiplication by `i` on every tangent
space. -/
@[simp]
theorem ofComplexManifold_apply (x : M) (v : E) : ofComplexManifold E M x v = Complex.I • v :=
  ofTangentCoordChangeISMul_apply tangentCoordChange_I_smul x v

/-- The real differential of an inverse complex chart intertwines multiplication by `i` with
its induced almost complex structure. -/
theorem ofComplexManifold_apply_mfderivWithin_extChartAt_symm {x₀ : M} {z v : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) z v) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (Complex.I • v) := by
  exact (ofComplexManifold_apply (E := E) _ _).trans
    (mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) hz Complex.I v).symm

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Pseudoholomorphic maps are holomorphic maps -/

section Pseudoholomorphic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {f : M → N} {s : Set M} {x : M}

end Pseudoholomorphic

section ComplexModelSpace

variable {F G H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ F H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I ∞ X]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {J : SmoothAlmostComplexStructure I X}

end ComplexModelSpace

/-! ### Integrability -/

namespace SmoothAlmostComplexStructure

variable [FiniteDimensional ℂ E]

end SmoothAlmostComplexStructure

/-! ### Orientation of derivatives on a Riemann surface -/

end TauCeti
