/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/MapCoeff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Coefficient maps and coefficient scalars of differential forms

A continuous real-linear map `L : F →L[ℝ] G` of coefficient spaces sends an `F`-valued
differential form to the `G`-valued form `RoughForm.mapCoeff L φ`, obtained by applying `L` to
each value. This preserves regularity, commutes with pullback, and commutes with the exterior
derivative of differentiable forms. On smooth forms it is the real-linear map
`SmoothForm.mapCoeff L`.

Scalars acting on the coefficients act on smooth forms through the coefficient map given by
multiplication by the scalar. When `F` is a complex vector space, this makes
`SmoothForm I M F k` a complex vector space whose complex scalars restrict to its existing real
scalars, as needed for complex-valued forms on complex manifolds, and the exterior derivative
and pullback are complex-linear. The scalar action is defined on underlying forms pointwise,
so for real scalars it agrees with the submodule action on `SmoothForm I M F k` up to reducible
unfolding of instances. Coefficient conjugation of complex-valued forms is conjugate-linear.

The paired wedge is natural for coefficient maps intertwining two pairings. A pairing that turns
multiplication by one scalar into multiplication by another makes the wedge of smooth forms
semilinear in the same way; in particular, the wedge for a complex-bilinear pairing of complex
coefficient spaces is complex-linear in each form. Coefficient conjugation is multiplicative for
the wedge of complex-valued forms given by complex multiplication.

## Main declarations

* `TauCeti.RoughForm.mapCoeff`, `TauCeti.SmoothForm.mapCoeff`: coefficient maps of forms.
* `TauCeti.IsSmoothForm.mapCoeff`: coefficient maps preserve regularity.
* `TauCeti.SmoothForm.mapCoeff_add_left`, `TauCeti.SmoothForm.mapCoeff_smul_left`,
  `TauCeti.SmoothForm.mapCoeff_sum_left`: the coefficient map is linear in the map of
  coefficient spaces.
* `TauCeti.SmoothForm.exists_mapCoeff_flip_ne_zero`: a nonzero form has a nonzero real component
  under a nondegenerate real-valued pairing.
* `TauCeti.mextDerivWithin_mapCoeff`, `TauCeti.mextDeriv_mapCoeff`: naturality of the exterior
  derivative in the coefficient space.
* `TauCeti.mpullbackWithin_mapCoeff`, `TauCeti.mpullback_mapCoeff`: coefficient maps commute
  with pullback.
* `TauCeti.SmoothForm.instModule`: the action of scalars on the coefficients, for instance
  complex scalars on complex-valued forms, with `TauCeti.SmoothForm.smul_toRoughForm` and
  `TauCeti.SmoothForm.smul_eq_mapCoeff`.
* `TauCeti.SmoothForm.mextDerivₗ_smul`, `TauCeti.SmoothForm.mpullback_smul`: the exterior
  derivative and pullback are linear for these scalars.
* `TauCeti.SmoothForm.mapCoeff_conj_smul`: coefficient conjugation is conjugate-linear.
* `TauCeti.RoughForm.mapCoeff_wedgeWith`, `TauCeti.SmoothForm.mapCoeff_wedgeWith`: naturality of
  the paired wedge in the coefficients.
* `TauCeti.SmoothForm.wedgeWith_smul_left_of_map_smul`,
  `TauCeti.SmoothForm.wedgeWith_smul_right_of_map_smul`: the paired wedge is linear, or
  semilinear, for scalars acting on the coefficients compatibly with the pairing.
* `TauCeti.SmoothForm.mapCoeff_conj_wedgeWith_mul`: coefficient conjugation of the wedge of
  complex-valued forms.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff ComplexConjugate

namespace TauCeti

variable {E H M E' H' M' F G G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {k : ℕ}

/-! ### Coefficient maps of rough forms -/

namespace RoughForm

/-- The form obtained by applying a fixed continuous linear map of coefficient spaces to the
values of a form. -/
def mapCoeff (L : F →L[ℝ] G) (φ : RoughForm I M F k) : RoughForm I M G k :=
  fun x ↦ L.compContinuousAlternatingMap (φ x)

@[simp]
theorem mapCoeff_apply (L : F →L[ℝ] G) (φ : RoughForm I M F k) (x : M)
    (v : Fin k → TangentSpace I x) : mapCoeff L φ x v = L (φ x v) :=
  (rfl)

/-- In every chart, the coordinate expression of a coefficient map of a form is the coefficient
map of its coordinate expression. -/
theorem inChartAt_mapCoeff (L : F →L[ℝ] G) (φ : RoughForm I M F k) (x₀ : M) :
    (mapCoeff L φ).inChartAt x₀ = fun z ↦ L.compContinuousAlternatingMap (φ.inChartAt x₀ z) := by
  ext z v
  simp only [inChartAt_apply, mapCoeff_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply]

end RoughForm

/-- A coefficient map preserves the regularity of a form. -/
theorem IsSmoothForm.mapCoeff [IsManifold I 1 M] {n : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) (L : F →L[ℝ] G) : IsSmoothForm I n (RoughForm.mapCoeff L φ) :=
  IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ by
    rw [RoughForm.inChartAt_mapCoeff]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin k) L).contDiff
      |>.comp_contDiffWithinAt (hφ.contDiffWithinAt_inChartAt_self x)

/-- The exterior derivative is natural in the coefficient space, at a point where the
coordinate expression of the form is differentiable within the set. -/
theorem mextDerivWithin_mapCoeff (L : F →L[ℝ] G) {φ : RoughForm I M F k} {s : Set M} {x : M}
    (hs : UniqueMDiffWithinAt I s x)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x)) :
    mextDerivWithin (RoughForm.mapCoeff L φ) s x =
      L.compContinuousAlternatingMap (mextDerivWithin φ s x) := by
  rw [mextDerivWithin_def, mextDerivWithin_def, RoughForm.inChartAt_mapCoeff]
  exact L.extDerivWithin_compContinuousAlternatingMap hs hφ

/-- The exterior derivative of a `C¹` form is natural in the coefficient space. -/
theorem mextDeriv_mapCoeff [IsManifold I 1 M] (L : F →L[ℝ] G) {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I 1 φ) :
    mextDeriv (RoughForm.mapCoeff L φ) = RoughForm.mapCoeff L (mextDeriv φ) := by
  funext x
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_mapCoeff L (uniqueMDiffWithinAt_univ I) (by
    simpa using (hφ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)

/-! ### Coefficient maps of smooth forms -/

namespace SmoothForm

variable [IsManifold I 1 M]

variable [IsManifold I' 1 M']

/-! ### Scalars acting on the coefficients -/

section Scalars

variable {S : Type*}

end Scalars

end SmoothForm

/-! ### Coefficient maps and scalars of wedge products -/

section Wedge

variable {F₁ F₂ F₃ G₁ G₂ G₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
  {l : ℕ}

namespace SmoothForm

variable [IsManifold I 1 M]

section Scalars

variable {S S' : Type*} [Monoid S'] [DistribMulAction S' F₃] [ContinuousConstSMul S' F₃]
  [SMulCommClass ℝ S' F₃]

end Scalars

end SmoothForm

end Wedge

end TauCeti
