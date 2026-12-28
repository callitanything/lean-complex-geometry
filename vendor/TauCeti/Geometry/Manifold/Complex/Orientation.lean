/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/Orientation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.LinearEquiv
public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.LinearAlgebra.Complex.Orientation
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The canonical orientation of a complex manifold

The real Jacobian determinant of a holomorphic map between open subsets of a finite-dimensional
complex vector space `E` is the squared modulus of its complex Jacobian determinant. Hence a
holomorphic map preserves the real orientation of `E` exactly where its complex derivative is
invertible (`TauCeti.orientationPreservingOn_iff_det_fderiv_ne_zero`), and every holomorphic
coordinate change, with holomorphic inverse, preserves orientation
(`TauCeti.contDiffGroupoid_complex_le_orientationPreservingGroupoid`).

Consequently the holomorphic charts of a complex manifold `M` modelled on `𝓘(ℂ, E)` form an
oriented atlas of the underlying real manifold, modelled on `𝓘(ℝ, E)`. Transporting the canonical
real orientation `TauCeti.complexOrientation E` of the model, the orientation of the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` for any complex basis `b`, through these charts gives the canonical
orientation `TauCeti.complexManifoldOrientation E M` of `M`. It is a manifold orientation in the
sense of `TauCeti.Manifold.Orientation`.

The construction involves no choice: the derivative of *every* chart of the maximal holomorphic
atlas carries the canonical orientation of each tangent space to that of the model
(`TauCeti.map_orientationAt_complexManifoldOrientation`), and this property, required of the
preferred charts only, characterizes it (`TauCeti.eq_complexManifoldOrientation_iff`).

Integration of top-degree forms uses orientation lifts indexed by the form degree, which is the
real dimension `finrank ℝ E`. Reindexing the canonical
orientation of the model along `2 * finrank ℂ E = finrank ℝ E` gives the canonical orientation
lift `TauCeti.complexOrientationLift E M`, indexed by `Fin (finrank ℝ E)`, all of whose chart
signs are `1`: holomorphic coordinate changes have positive real Jacobian determinant. It is the
only lift with this model orientation representing the canonical orientation
(`TauCeti.eq_complexOrientationLift_iff`).

Since a local biholomorphism pulls holomorphic charts back to holomorphic charts, the canonical
orientation is natural: it is the pullback of the canonical orientation of the target along any
local biholomorphism. Applied to the inclusion of an open subset, this says that the canonical
orientation restricts to open submanifolds.

The product `M × M'` of complex manifolds modelled on `𝓘(ℂ, E)` and `𝓘(ℂ, E')` is modelled on
`𝓘(ℂ, E).prod 𝓘(ℂ, E')` rather than on `𝓘(ℂ, E × E')`, so its orientation is the ordered product
`Manifold.Orientation.prod` of the canonical orientations of the factors, `M` before `M'`. This
product orientation is the canonical one: the derivative of every product `Prod.map e e'` of
holomorphic charts carries it to the canonical real orientation of `E × E'`
(`TauCeti.map_orientationAt_prod_complexManifoldOrientation`), and this property of the preferred
product charts characterizes it (`TauCeti.eq_prod_complexManifoldOrientation_iff`). The linear
input is `TauCeti.prod_complexOrientation`. Exchanging factors of real dimensions `m` and `n`
multiplies product orientations by `(-1) ^ (m * n)`; both real dimensions are even here, so
`Prod.swap : M × M' → M' × M` carries the canonical orientation of `M × M'` to that of `M' × M`
(`TauCeti.isOrientationPreservingAt_swap_prod_complexManifoldOrientation`).

More generally, any boundaryless complex model `I : ModelWithCorners ℂ E H` restricts scalars to
`I.restrictScalars ℝ : ModelWithCorners ℝ E H` on the same chart carrier `H`. Holomorphic
coordinate changes in `I` preserve orientation in `I.restrictScalars ℝ`
(`ModelWithCorners.contDiffGroupoid_complex_le_orientationPreservingGroupoid_restrictScalars`),
giving the canonical orientation `I.complexManifoldOrientation M` and canonical lift
`I.complexOrientationLift M`, which agree with `complexManifoldOrientation E M` and
`complexOrientationLift E M` on `𝓘(ℂ, E)`.

Because restriction of scalars commutes with `ModelWithCorners.transContinuousLinearEquiv`,
recharting `I` along a complex continuous linear equivalence `e : E ≃L[ℂ] F` transports the
canonical orientation along `e.restrictScalars' ℝ` to the canonical orientation of the recharted
complex manifold
(`ModelWithCorners.orientationAt_transContinuousLinearEquiv_complexManifoldOrientation`,
`ModelWithCorners.complexManifoldOrientation_transContinuousLinearEquiv_self`). Recharting along a
real continuous linear equivalence `e : E ≃L[ℝ] G` preserves the transported orientation
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_id_transContinuousLinearEquiv`); by
contrast, comparing `I.complexManifoldOrientation M` against the orientation of the recharted
manifold with a *separately fixed* model orientation has `orientationSign` equal to the sign of the
real determinant of `e`
(`ModelWithCorners.orientationSign_toTransContinuousLinearEquiv_complexManifoldOrientation`,
`TauCeti.orientationSign_id_conjCLE`). On `EuclideanSpace ℂ (Fin n)`,
recharting to `TauCeti.complexEuclideanRealModel n` along
`TauCeti.complexEuclideanRealLinearIsometryEquiv n` carries the canonical orientation to the
standard orientation of `EuclideanSpace ℝ (Fin (2 * n))`.

## Main declarations

* `TauCeti.orientationPreservingOn_iff_det_fderiv_ne_zero`: a holomorphic map preserves the real
  orientation exactly where its complex derivative has nonzero determinant.
* `TauCeti.contDiffGroupoid_complex_le_orientationPreservingGroupoid`: holomorphic coordinate
  changes preserve orientation; contrast
  `TauCeti.not_contDiffGroupoid_le_orientationPreservingGroupoid`.
* `TauCeti.isOrientedAtlas_maximalAtlas_complex`: the holomorphic charts form an oriented atlas.
* `TauCeti.complexManifoldOrientation`, `ModelWithCorners.complexManifoldOrientation`: the canonical
  orientation of a complex manifold.
* `TauCeti.orientationAt_complexManifoldOrientation`: its tangent orientation at a point, read
  through any holomorphic chart.
* `TauCeti.orientationAt_reindex_complexManifoldOrientation_complex`: on a Riemann surface, the
  canonical orientation reindexed to `Fin 2` is `Complex.orientation` at every point.
* `TauCeti.complexOrientationLift`, `ModelWithCorners.complexOrientationLift`: the canonical
  orientation as a lift indexed by `Fin (finrank ℝ E)`, with all chart signs `1`
  (`TauCeti.complexOrientationLift_sign`).
* `TauCeti.orientationAt_complexOrientationLift` and `TauCeti.eq_complexOrientationLift_iff`: it
  represents the reindexed canonical orientation, and is characterized by this and its model
  orientation.
* `IsLocalDiffeomorphAt.isOrientationPreservingAt_complexManifoldOrientation`,
  `Diffeomorph.isOrientationPreservingAt_complexManifoldOrientation`: local biholomorphisms, and in
  particular biholomorphisms, preserve canonical orientations.
* `IsLocalDiffeomorph.complexManifoldOrientation_eq_pullback`: the canonical orientation is the
  pullback of the canonical orientation of the target along any local biholomorphism.
* `TauCeti.complexManifoldOrientation_opens_eq_pullback`: the canonical orientation of an open
  subset is the restriction of the canonical orientation of the ambient manifold, that is, its
  pullback along the inclusion.
* `TauCeti.map_orientationAt_prod_complexManifoldOrientation`: products of holomorphic charts carry
  the product of canonical orientations to the canonical orientation of the product model.
* `TauCeti.eq_prod_complexManifoldOrientation_iff`: this property of the preferred product charts
  characterizes the product of canonical orientations.
* `TauCeti.isOrientationPreservingAt_swap_prod_complexManifoldOrientation`: exchanging the factors
  preserves the products of canonical orientations, with no sign.

* `ModelWithCorners.complexManifoldOrientation_transContinuousLinearEquiv_self`,
  `ModelWithCorners.orientationAt_transContinuousLinearEquiv_complexManifoldOrientation`:
  compatibility with complex continuous linear recharting.
* `ModelWithCorners.orientationSign_toTransContinuousLinearEquiv_complexManifoldOrientation`,
  `TauCeti.orientationSign_id_conjCLE`: comparison with a fixed canonical
  model orientation under real continuous linear recharting has the sign of the real determinant.
* `TauCeti.orientationAt_complexManifoldOrientation_complexEuclideanRealModel`: recharting to
  `complexEuclideanRealModel n` carries the canonical orientation to the standard Euclidean one.

## Implementation notes

Tangent orientations are stated for the underlying real manifold structure
`IsManifold 𝓘(ℝ, E) n M` (or `IsManifold (I.restrictScalars ℝ) n M` for a general boundaryless
complex model `I`), obtained from the complex one by `IsManifold.restrictScalars` and
`ModelWithCorners.isManifold_restrictScalars`. Alongside
`TauCeti.ComplexManifold.isManifold_restrictScalars_real` and
`TauCeti.ComplexManifold.isManifold_complexEuclideanRealModel`, this file provides the scoped
instance `TauCeti.ComplexManifold.isManifold_real`, so callers enable them with
`open scoped TauCeti.ComplexManifold`. Since `IsManifold` is a `Prop`, any other proof of the real
structure works as well.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, §1.2 and §2.1.
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### Holomorphic coordinate changes preserve orientation -/

/-- A holomorphic map on an open subset of a finite-dimensional complex vector space preserves the
real orientation exactly where its complex derivative has nonzero determinant: its real Jacobian
determinant is the squared modulus of the complex one. -/
theorem orientationPreservingOn_iff_det_fderiv_ne_zero {f : E → E} {s : Set E} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) :
    OrientationPreservingOn 𝓘(ℝ, E) f s ↔
      ∀ x ∈ s, LinearMap.det (fderiv ℂ f x : E →ₗ[ℂ] E) ≠ 0 := by
  simp only [orientationPreservingOn_iff, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, range_id, fderivWithin_univ, differentiableWithinAt_univ,
    id_eq]
  refine forall₂_congr fun x hx ↦ ?_
  have hfx : DifferentiableAt ℂ f x := hf.differentiableAt (hs.mem_nhds hx)
  rw [hfx.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_pos]
  simp [hfx.restrictScalars ℝ]

/-- An open partial homeomorphism of a finite-dimensional complex vector space which is
holomorphic on its source, with inverse holomorphic on its target, preserves orientation on its
source. -/
theorem _root_.OpenPartialHomeomorph.orientationPreservingOn_of_differentiableOn
    (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℂ e e.source) (he' : DifferentiableOn ℂ e.symm e.target) :
    OrientationPreservingOn 𝓘(ℝ, E) e e.source := by
  refine (orientationPreservingOn_iff_det_fderiv_ne_zero e.open_source he).2 fun x hx ↦ ?_
  exact e.det_fderiv_ne_zero hx (he.differentiableAt (e.open_source.mem_nhds hx))
    (he'.differentiableAt (e.open_target.mem_nhds (e.map_source hx)))

/-- Holomorphic coordinate changes preserve orientation: for `n ≠ 0`, the `C^n` groupoid of the
complex model `𝓘(ℂ, E)` is contained in the orientation-preserving groupoid of the underlying real
model `𝓘(ℝ, E)`. For real coordinate changes this fails
(`TauCeti.not_contDiffGroupoid_le_orientationPreservingGroupoid`). -/
theorem contDiffGroupoid_complex_le_orientationPreservingGroupoid (n : ℕ∞ω) [NeZero n] :
    contDiffGroupoid n 𝓘(ℂ, E) ≤ orientationPreservingGroupoid 𝓘(ℝ, E) := by
  intro e he
  have hn : n ≠ 0 := NeZero.ne n
  have hdiff (e : OpenPartialHomeomorph E E) (he : e ∈ contDiffGroupoid n 𝓘(ℂ, E)) :
      DifferentiableOn ℂ e e.source := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he
    simpa [contDiffPregroupoid] using he.1.differentiableOn hn
  exact mem_orientationPreservingGroupoid_iff.2
    ⟨e.orientationPreservingOn_of_differentiableOn (hdiff e he)
      (hdiff e.symm ((contDiffGroupoid n 𝓘(ℂ, E)).symm he)),
    e.symm.orientationPreservingOn_of_differentiableOn
      (hdiff e.symm ((contDiffGroupoid n 𝓘(ℂ, E)).symm he)) (hdiff e he)⟩

/-! ### The canonical orientation of a complex manifold -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The atlas of a complex manifold has orientation-preserving coordinate changes, as a real
manifold. -/
instance hasGroupoid_orientationPreservingGroupoid_of_complex [IsManifold 𝓘(ℂ, E) 1 M] :
    HasGroupoid M (orientationPreservingGroupoid 𝓘(ℝ, E)) :=
  hasGroupoid_of_le (G₁ := contDiffGroupoid 1 𝓘(ℂ, E)) inferInstance
    (contDiffGroupoid_complex_le_orientationPreservingGroupoid 1)

/-- For `n ≠ 0`, the maximal holomorphic `C^n` atlas of a complex manifold is an oriented atlas of
the underlying real `C^n` manifold. -/
theorem isOrientedAtlas_maximalAtlas_complex (n : ℕ∞ω) [NeZero n] [IsManifold 𝓘(ℂ, E) n M] :
    IsOrientedAtlas 𝓘(ℝ, E) n (IsManifold.maximalAtlas 𝓘(ℂ, E) n M) where
  subset_maximalAtlas := IsManifold.maximalAtlas_subset_restrictScalars ℝ
  exists_mem_source x := ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x⟩
  symm_trans_mem he he' := contDiffGroupoid_complex_le_orientationPreservingGroupoid n
    (IsManifold.compatible_of_mem_maximalAtlas he he')

namespace ComplexManifold

/-- A complex `C^n` manifold is, with the same charts, a real `C^n` manifold modelled on
`𝓘(ℝ, E)`. Tangent orientations of a complex manifold are stated for this real structure. It is
a scoped instance, available after `open scoped TauCeti.ComplexManifold`. -/
scoped instance isManifold_real {n : ℕ∞ω} {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [h : IsManifold 𝓘(ℂ, E) n X] : IsManifold 𝓘(ℝ, E) n X :=
  h.restrictScalars ℝ

end ComplexManifold

open scoped ComplexManifold

variable [IsManifold 𝓘(ℂ, E) 1 M]

omit [FiniteDimensional ℂ E] in
/-- The real dimension `finrank ℝ E = 2 * finrank ℂ E` indexes the canonical orientations. -/
theorem card_fin_two_mul_finrank_complex :
    Fintype.card (Fin (2 * finrank ℂ E)) = finrank ℝ E := by
  rw [Fintype.card_fin, finrank_real_of_complex]

variable (E M) in
/-- The canonical orientation of a complex manifold `M` modelled on `𝓘(ℂ, E)`, as a manifold
orientation of its underlying real manifold. Every holomorphic chart carries it to the canonical
real orientation `TauCeti.complexOrientation E` of the model
(`TauCeti.map_orientationAt_complexManifoldOrientation`). -/
def complexManifoldOrientation : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * finrank ℂ E)) :=
  (isOrientedAtlas_maximalAtlas_complex (M := M) 1).orientation (complexOrientation E)
    card_fin_two_mul_finrank_complex

/-- At every point `x`, the canonical orientation of the tangent space, read in the preferred
chart at `x`, is the canonical real orientation of the model. -/
@[simp]
theorem orientationAt_complexManifoldOrientation_eq_complexOrientation (x : M) :
    (complexManifoldOrientation E M).orientationAt x = complexOrientation E :=
  (isOrientedAtlas_maximalAtlas_complex 1).orientationAt_orientation _ _
    (IsManifold.chart_mem_maximalAtlas x)

/-! ### The orientation lift indexed by the real dimension -/

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]

/-! ### Naturality under local biholomorphisms -/

/-! ### Open submanifolds -/

/-! ### Products -/

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') 1 M']

end Prod

end TauCeti

/-! ### Boundaryless complex models and restriction of scalars -/

namespace ModelWithCorners

open TauCeti
open scoped Topology TauCeti.ComplexManifold

section RestrictScalars

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace H]

variable (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M]

end RestrictScalars

/-! ### Recharting along complex continuous linear equivalences -/

section ComplexLinearEquiv

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

end ComplexLinearEquiv

/-! ### Recharting along real continuous linear equivalences and sign of the real determinant -/

section RealLinearEquiv

variable {E G H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

end RealLinearEquiv

end ModelWithCorners

namespace TauCeti

open scoped ComplexManifold

section SelfAndSpecializations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

end SelfAndSpecializations

section Conj

end Conj

section Euclidean

end Euclidean

end TauCeti
