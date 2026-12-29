/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Instances/Sphere.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Normed.Group.BallSphere
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.NumberTheory.Real.Irrational

/-!
# The stereographic charts of the sphere, and the smooth embeddings of spheres induced by
linear isometries

Mathlib charts the unit sphere of an `(n + 1)`-dimensional real inner product space by
stereographic projection, the preferred chart at `v` projecting from the antipode `-v`
(`EuclideanSpace.instChartedSpaceSphere`). This file records the facts about these charts
that computations in a chart at a chosen point use: which stereographic projection the preferred
chart is, that the extended chart at `v` sends `v` to the origin of the model space, and that the
inverse of a stereographic chart is a smooth embedding of the model space into the sphere. Read in
the ambient space, the inverse of stereographic projection has injective derivative, so it is a
regular parametrization of the sphere minus a point. Stereographic projection from `v` is a
diffeomorphism from the sphere minus `v` onto the model space, and from the sphere minus `v` and
`-v` onto the punctured model space, since it sends exactly `-v` to the origin.

It then uses the charts to show that a linear isometry `ι : F →ₗᵢ[ℝ] E` restricts to a smooth
embedding of unit spheres, `LinearIsometry.unitSphereMap`. Stereographic projection is defined
from inner products and orthogonal projections, both of which `ι` preserves, so `ι` carries the
stereographic chart at `v` to the stereographic chart at `ι v`: in those two charts, `ι` reads as a
linear isometry `LinearIsometry.stereographicModelMap` of the model Euclidean spaces, and a linear
isometry is the inclusion of a factor in a product decomposition
(`LinearIsometry.prodOrthogonalRangeEquiv`). That is the normal form Mathlib's
`Manifold.IsImmersionAt` asks for, and together with the isometric embedding of the spheres it
makes the restriction a smooth embedding. Great circles, the geometric presentation of the unknot,
are the case of a linear isometry `ℂ →ₗᵢ[ℝ] E`. A family of linear isometries depending smoothly on
a parameter likewise acts smoothly on the sphere.

Finally, the covering map `Circle.exp : ℝ → S¹` has injective derivative everywhere, so that a
loop and its lift to `ℝ` have the same tangent lines, and its local inverse, the argument, is smooth
away from `-1`. A differentiable path or loop in a sphere of dimension at least two omits a point,
allowing the entire path or loop to be read in one stereographic chart.

A `C¹` map from the unit sphere into a normed real vector space is Lipschitz for
the chord distance induced by the ambient norm.

## Main results

* `TauCeti.finrank_euclideanSpace_fin_succ_fact`: the dimension of `ℝⁿ⁺¹`, in the form the
  stereographic charts of its unit sphere take it.
* `TauCeti.injective_fderiv_stereoInvFunAux_comp_coe`: the inverse of stereographic projection
  from `v`, as a map from `(ℝ ∙ v)ᗮ` to the ambient space, has injective derivative.
* `TauCeti.coe_stereographic_symm_apply`: the value of the inverse of stereographic projection
  from `v`, read in the ambient space.
* `TauCeti.inner_coe_stereographic_symm_apply`, `TauCeti.inner_coe_stereographic'_symm_apply`:
  the inner product with `v` of the point of the sphere at `w` under the inverse of stereographic
  projection from `v`.
* `TauCeti.fact_finrank_orthogonal_span_singleton_coe_sphere`: the orthogonal complement `v^⊥` of
  a point `v` of `Sⁿ⁺¹` has dimension `n + 1`, so its unit sphere, the sphere of unit tangent
  vectors at `v`, is an `n`-dimensional manifold.
* `LinearIndependent.finCons_mvfderiv_coe_sphere`: a point `u` of the sphere followed by the image
  in the ambient space of a linearly independent family of tangent vectors at `u` is linearly
  independent.
* `TauCeti.exists_mvfderiv_coe_sphere_eq`: a vector orthogonal to a point of the sphere is the
  image in the ambient space of a tangent vector at that point.
* `TauCeti.chartAt_sphere`: the preferred chart at `v` is `stereographic' n (-v)`.
* `ContMDiff.exists_lipschitzWith_of_sphere`: a `C¹` map from the unit sphere into a normed real
  vector space is Lipschitz for chord distance.
* `TauCeti.extChartAt_sphere`: the same identification for the preferred extended chart.
* `TauCeti.extChartAt_sphere_apply_self`: the preferred extended chart at `v` sends `v` to `0`.
* `TauCeti.extChartAt_sphere_apply_neg`: its total extension also sends the pole `-v` to `0`.
* `TauCeti.stereographic'_apply_self`: the total stereographic projection sends its pole to `0`.
* `TauCeti.isSmoothEmbedding_stereographic'_symm`: the inverse of a stereographic chart is a
  smooth embedding of the model space into the sphere.
* `TauCeti.coe_comp_stereographic'_symm`, `TauCeti.contDiff_coe_comp_stereographic'_symm`,
  `TauCeti.injective_fderiv_coe_comp_stereographic'_symm`: read in the ambient space, the inverse
  of a stereographic chart is `stereoInvFunAux` precomposed with a linear isometry, so it is smooth
  with injective derivative.
* `TauCeti.norm_coe_stereographic'_symm_sub_sq`, `TauCeti.norm_coe_stereographic'_symm_add_sq`:
  in the stereographic chart from `v`, the point at `y` is at squared distance `16 / (‖y‖² + 4)`
  from `v` and `4 ‖y‖² / (‖y‖² + 4)` from `-v`.
* `TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top`: the complements of two antipodal
  points cover the sphere.
* `TauCeti.stereographicDiffeomorph`, `TauCeti.stereographicPuncturedDiffeomorph`: stereographic
  projection from `v` as a diffeomorphism from the sphere minus `v` onto `ℝⁿ`, and from the sphere
  minus `v` and `-v` onto `ℝⁿ \ {0}`.
* `LinearIsometry.stereographic'_unitSphereMap`: the stereographic charts read a linear isometry
  of unit spheres as a linear isometry of the model spaces.
* `LinearIsometry.isSmoothEmbedding_unitSphereMap`: the restriction of a linear isometry to the
  unit spheres is a smooth embedding, at every differentiability order.
* `TauCeti.contMDiff_unitSphereEquiv_apply`: a smooth family of linear isometries acts smoothly
  on the unit sphere.
* `Circle.instContMDiffSMul`, `Circle.instContMDiffConstSMul`: the circle acts smoothly on every
  complex normed space by scalar multiplication.
* `Circle.instContMDiffSMulSphere`: the circle acts smoothly on the unit sphere of a complex inner
  product space.
* `TauCeti.contMDiff_circleExp_two_pi_mul`: the standard loop `t ↦ exp (2π i t)` of the circle is
  smooth.
* `TauCeti.injective_mfderiv_circleExp`, `TauCeti.surjective_mfderiv_circleExp`: the derivative of
  `Circle.exp : ℝ → S¹` is bijective.
* `TauCeti.mvfderiv_coe_mfderiv_circleExp`: read in `ℂ`, the generator of `t ↦ exp (t i)`, the
  velocity of `Circle.exp` at `0`, is `i`.
* `TauCeti.contMDiffAt_circle_arg`: the argument is smooth on the circle away from `-1`.
* `TauCeti.isLocalDiffeomorphAt_circleExp`: `Circle.exp : ℝ → S¹` is a `Cⁿ` local diffeomorphism
  at every point, for every `n`.
* `TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`: so is the covering `t ↦ exp (2π i t)` of the
  circle by the real line.
* `TauCeti.toSpanSingleton_deriv_comp_circleExp`,
  `TauCeti.toSpanSingleton_deriv_chart_comp_circleExp`: the chain rule for a map of the circle read
  along `Circle.exp`, into a normed space or, through a chart, into a manifold.
* `TauCeti.contDiffOn_chart_comp_circleExp`: a `Cⁿ` map of the circle, read in a chart of the
  maximal atlas along `Circle.exp` on an arc, is `Cⁿ`.
* `TauCeti.deriv_chart_comp_circleExp_eq`, `TauCeti.deriv_chart_comp_circleExp_ne_zero`: two maps
  of the circle agreeing to first order at `exp (t i)` have the same velocity at `t` when read in a
  chart of the maximal atlas along `Circle.exp`, and that velocity is nonzero for an immersion.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq`: two maps of the circle into a normed space
  with the same velocity at `t` along `Circle.exp` have the same derivative at `exp (t i)`.
* `TauCeti.deriv_comp_circleExp_ne_zero_and_range_mfderiv`: lifting along `Circle.exp` a map of
  the circle with injective derivative at `exp (t i)` gives a nonzero derivative at `t` spanning
  its tangent line there.
* `TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero`: conversely, a map of the circle
  whose lift along `Circle.exp` has nonzero derivative at `t` has injective derivative at
  `exp (t i)`.
* `TauCeti.smul_deriv_coe_comp_circleExp`: the chain rule for a loop in a sphere read along
  `Circle.exp` in the ambient space.
* `TauCeti.inner_deriv_coe_comp_circleExp_eq_zero`,
  `TauCeti.deriv_coe_comp_circleExp_ne_zero`: the velocity of a loop in a sphere, read along
  `Circle.exp` in the ambient space, is tangent to the sphere, and nonzero where the loop is
  immersive.
* `TauCeti.mfderiv_eq_of_deriv_coe_comp_circleExp_eq`,
  `TauCeti.deriv_coe_comp_circleExp_eq_of_mfderiv_eq`: two loops in a sphere through the same point
  have the same derivative there exactly when they have the same velocity, read along
  `Circle.exp`.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq_prod`: two maps of `S¹ × ℝ` into `Sⁿ × ℝ` which
  agree on a line `{z₀} × ℝ` have the same derivative at `(z₀, t)` when their slices at time `t`
  have the same velocity at `z₀` along `Circle.exp`.
* `TauCeti.deriv_coe_fst_comp_circleExp_ne_zero`: for such a map which is the line `s ↦ (y, s)`
  over `z₀` and has injective derivative, the sphere component of the slice has nonzero velocity.
* `TauCeti.exists_contMDiff_circle_hasDerivAt`: an arbitrarily small smooth function on the circle
  vanishing at a given point with velocity `1` there along `Circle.exp`.
* `TauCeti.exists_notMem_range_circle_sphere`: a differentiable loop in a sphere of dimension
  at least two omits a point.
* `TauCeti.contMDiff_coe_sphere_compl_zero`, `TauCeti.contMDiff_normalize_sphere`: the inclusion
  of the unit sphere into the punctured space `E \ {0}` and the radial projection
  `x ↦ x / ‖x‖` back onto the sphere are smooth; `TauCeti.contMDiff_normalize_compl_zero` is the
  radial projection read in `E`, and `TauCeti.contDiffAt_sphereExtend` pulls back `C^m` regularity
  along the radial projection to the `0`-homogeneous radial extension, and
  `TauCeti.contDiffAt_sphereCone` to the cone over a map on the sphere.
* `TauCeti.norm_sub_le_of_norm_fderiv_sphereExtend_le`: a bound on the derivative of the radial
  extension on the annulus `1 / 2 ≤ ‖y‖ ≤ 1` bounds the differences of a map on short chords.
* `TauCeti.coeSphereMap`, `TauCeti.normalizeSphereMap`: the inclusion of the sphere into `E` and
  the radial projection of the punctured space onto the sphere, as bundled `C^m` maps.
* `TauCeti.conjSphere`, `TauCeti.contMDiff_conjSphere`: complex conjugation on the unit circle
  of `ℂ`, a smooth involution.
* `TauCeti.contMDiff_zpow_sphere`, `TauCeti.mvfderiv_coe_zpow_sphere_apply`: the power maps
  `z ↦ z ^ k` of the unit circle of `ℂ` are smooth, and read in `ℂ` the derivative of `z ↦ z ^ k`
  at `z` is multiplication by `k z ^ (k - 1)`.
-/

public section

noncomputable section

open Function Manifold Metric Module Set TopologicalSpace
open scoped Manifold InnerProductSpace ContDiff

namespace TauCeti

/-- The dimension of `ℝⁿ⁺¹`, in the form `Fact (finrank ℝ E = n + 1)` taken by the stereographic
charts of the unit sphere of `E`. Installed with `attribute [local instance]`, it lets results
stated for the unit sphere of a general `E` apply to the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem finrank_euclideanSpace_fin_succ_fact (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Stereographic

section OrthogonalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1 + 1)]

end OrthogonalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The inverse of a stereographic chart is a smooth embedding of the model Euclidean space into
the sphere, onto the complement of the centre of projection: read in that same chart it is the
identity. -/
theorem isSmoothEmbedding_stereographic'_symm (v : sphere (0 : E) 1) {k : ℕ∞ω} :
    IsSmoothEmbedding (𝓡 n) (𝓡 n) k (stereographic' n v).symm := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun w ↦ ?_,
    ((stereographic' n v).symm.isOpenEmbedding (by simp)).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.prodUnique ℝ _ _)
    (OpenPartialHomeomorph.refl _) (stereographic' n v) (mem_univ w)
    ((stereographic' n v).map_target (by simp))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := k) w)
    (IsManifold.subset_maximalAtlas ⟨v, rfl⟩)
    (fun u _ ↦ (stereographic' n v).map_target (by simp)) fun u _ ↦ ?_
  simp

/-- Stereographic projection from `v` is a chart in the maximal atlas of the sphere, at every
regularity. -/
theorem stereographic'_mem_maximalAtlas (v : sphere (0 : E) 1) {k : ℕ∞ω} :
    stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) k (sphere (0 : E) 1) :=
  IsManifold.subset_maximalAtlas ⟨v, rfl⟩

/-- Stereographic projection from `v` sends the antipode `-v` to the origin. -/
@[simp]
theorem stereographic'_apply_neg (v : sphere (0 : E) 1) : stereographic' n v (-v) = 0 := by
  simp [stereographic', stereographic_apply_neg]

/-- Away from the centre `v` of projection, stereographic projection from `v` sends exactly the
antipode `-v` to the origin. -/
theorem stereographic'_eq_zero_iff {v x : sphere (0 : E) 1} (hx : x ≠ v) :
    stereographic' n v x = 0 ↔ x = -v :=
  ⟨fun h ↦ (stereographic' n v).injOn (by simpa using hx)
    (by simpa using (ne_neg_of_mem_unit_sphere ℝ v).symm)
    (h.trans (stereographic'_apply_neg v).symm), fun h ↦ h ▸ stereographic'_apply_neg v⟩

/-- The complements of two antipodal points cover the sphere. -/
theorem compl_singleton_sup_compl_singleton_neg_eq_top (v : sphere (0 : E) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ ⊔ ⟨{-v}ᶜ, isOpen_compl_singleton⟩ :
      Opens (sphere (0 : E) 1)) = ⊤ := by
  have := HasUniqueDiv.of_isTorsionFree ℝ E
  ext1
  simpa using compl_singleton_union_compl_singleton_neg one_ne_zero v

/-- Stereographic projection from `v`, as a smooth diffeomorphism from the sphere minus `v` onto the
model space `ℝⁿ`. -/
def stereographicDiffeomorph (v : sphere (0 : E) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens (sphere (0 : E) 1)) ≃ₘ⟮𝓡 n, 𝓡 n⟯
      EuclideanSpace ℝ (Fin n) where
  toFun x := stereographic' n v x
  invFun y := ⟨(stereographic' n v).symm y, by
    simpa using (stereographic' n v).map_target (x := y) (by simp)⟩
  left_inv x := Subtype.ext ((stereographic' n v).left_inv (by simp))
  right_inv y := (stereographic' n v).right_inv (by simp)
  contMDiff_toFun :=
    (contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas v)).comp_contMDiff
      contMDiff_subtypeVal fun x ↦ by simp
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (isSmoothEmbedding_stereographic'_symm v).contMDiff

/-- Stereographic projection from `v`, as a smooth diffeomorphism from the sphere minus `v` and `-v`
onto the punctured model space `ℝⁿ \ {0}`. -/
def stereographicPuncturedDiffeomorph (v : sphere (0 : E) 1) :
    (⟨{v}ᶜ ∩ {-v}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton⟩ :
        Opens (sphere (0 : E) 1)) ≃ₘ⟮𝓡 n, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      puncturedSpace (EuclideanSpace ℝ (Fin n)) where
  toFun x := ⟨stereographic' n v x, mem_puncturedSpace.mpr fun h ↦ x.property.2
      ((stereographic'_eq_zero_iff x.property.1).mp h)⟩
  invFun y := ⟨(stereographic' n v).symm y, by
    have hv : (stereographic' n v).symm y ≠ v := by
      simpa using (stereographic' n v).map_target (x := y) (by simp)
    refine ⟨hv, fun h ↦ mem_puncturedSpace.mp y.property ?_⟩
    have := (stereographic'_eq_zero_iff (n := n) hv).mpr (mem_singleton_iff.mp h)
    rwa [(stereographic' n v).right_inv (by simp)] at this⟩
  left_inv x := Subtype.ext ((stereographic' n v).left_inv (by simpa using x.property.1))
  right_inv y := Subtype.ext ((stereographic' n v).right_inv (by simp))
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas v)).comp_contMDiff
      contMDiff_subtypeVal fun x ↦ by simpa using x.property.1
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((isSmoothEmbedding_stereographic'_symm v).contMDiff.comp contMDiff_subtypeVal)

end TauCeti

/-! ### Smooth embeddings of spheres induced by linear isometries -/

namespace LinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
  [Fact (finrank ℝ F = m + 1)] (ι : F →ₗᵢ[ℝ] E)

variable {k : ℕ∞ω}

end LinearIsometry

/-! ### Smooth families of linear isometries acting on the sphere -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ∞ω} [IsManifold J k M]

end TauCeti

/-! ### The circle acting on complex normed spaces -/

namespace Circle

attribute [local instance] finrank_real_complex_fact'

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

end Circle

/-! ### The derivative of the circle exponential -/

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section ChartAlongCircleExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {n : WithTop ℕ∞}

end ChartAlongCircleExp

/-! ### Loops in a sphere read along `Circle.exp` -/

section SphereLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {f g : Circle → sphere (0 : E) 1} {t : ℝ}

end SphereLoop

/-! ### Maps of the cylinder over the circle, read along `Circle.exp` -/

section CircleCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

end CircleCylinder

/-! ### Points omitted by differentiable loops -/

/-! ### The unit sphere in the punctured space -/

section Punctured

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ∞ω}

/-- The radial projection `x ↦ x / ‖x‖` is smooth on the punctured space `E \ {0}`, an open subset
of `E`. -/
theorem contMDiff_normalize_compl_zero :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) m
      (fun x : puncturedSpace E ↦ NormedSpace.normalize (x : E)) := by
  simp only [NormedSpace.normalize]
  intro x
  have hx := mem_puncturedSpace.mp x.property
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt).smul contMDiff_subtypeVal.contMDiffAt

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The inclusion of the unit sphere of `E` into the punctured space `E \ {0}`, an open subset of
`E`, is smooth. -/
theorem contMDiff_coe_sphere_compl_zero :
    ContMDiff (𝓡 n) 𝓘(ℝ, E) m (fun x : sphere (0 : E) 1 ↦
      (⟨x, mem_puncturedSpace.mpr (ne_zero_of_mem_unit_sphere x)⟩ : puncturedSpace E)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_coe_sphere

/-- The radial projection `x ↦ x / ‖x‖` of the punctured space `E \ {0}`, an open subset of `E`,
onto the unit sphere is smooth. -/
theorem contMDiff_normalize_sphere :
    ContMDiff 𝓘(ℝ, E) (𝓡 n) m (fun x : puncturedSpace E ↦
      (⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize_eq_one_iff.2 (mem_puncturedSpace.mp x.property))⟩ :
          sphere (0 : E) 1)) :=
  contMDiff_normalize_compl_zero.codRestrict_sphere _

end Punctured

/-! ### Complex conjugation and powers on the unit circle -/

section ComplexCircle

attribute [local instance] finrank_real_complex_fact'

end ComplexCircle

end TauCeti
