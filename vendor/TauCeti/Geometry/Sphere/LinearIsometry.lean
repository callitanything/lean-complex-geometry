/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Sphere/LinearIsometry.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Maps.Proper.Basic

/-!
# Linear isometries of the unit sphere

A linear isometry equivalence preserves norms, so it restricts to an equivalence of unit spheres.
This file develops that restriction independently of the manifold structure on spheres.

## Main definitions

* `LinearIsometry.unitSphereMap`: the map of unit spheres obtained by restricting a linear
  isometry.
* `LinearIsometryEquiv.unitSphereEquiv`: the equivalence of unit spheres obtained by
  restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv`: the isometry equivalence of unit spheres
  obtained by restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul`: the isometry equivalence of unit
  spheres is the action of the isometry.
* `LinearIsometryEquiv.instMulActionUnitSphere`: the action of the linear isometry group of `E`
  on the unit sphere of `E`, which is by isometries.
* `LinearIsometryEquiv.isPretransitive_unitSphere`: for an inner product space over `ℝ` or `ℂ`
  this action is transitive.
* `LinearIsometryEquiv.instSMulCommClassUnitSphere`: over a normed field `𝕜`, this action commutes
  with the action of the unit scalars of `𝕜` on the unit sphere.

## Main results

* `LinearIsometry.isometry_unitSphereMap`, `LinearIsometry.isEmbedding_unitSphereMap`: the
  restriction of a linear isometry is an isometry, hence (for a normed source) a topological
  embedding.
* `LinearIsometry.exists_unitSphereMap_eq_of_inner_eq_zero`: a linear isometry from an
  `n`-dimensional space into a hyperplane `u^⊥` of an `(n + 1)`-dimensional space maps the unit
  sphere onto the unit vectors orthogonal to `u`.
* `LinearIsometryEquiv.isometry_unitSphereEquiv`: the restriction is an isometry.
* `TauCeti.LinearMap.eq_of_eqOn_unitSphere`: a real linear map is determined by its
  values on the unit sphere.
* `TauCeti.Sphere.exists_homeomorph_apply_eq`: a homeomorphism of the unit sphere of a real
  inner product space moves any point to any other.

## Implementation notes

The declarations extending `LinearIsometry` and `LinearIsometryEquiv` live in the root-level
`LinearIsometry` and `LinearIsometryEquiv` namespaces, so receiver notation elaborates. The
separate linear-map lemma remains in `TauCeti.LinearMap`; it has no explicit `LinearMap` receiver
for dot notation. Likewise the homogeneity of the sphere, whose explicit arguments are points of
the sphere, lives in `TauCeti.Sphere`.
-/

public section

open Metric Module

namespace LinearIsometry

section Seminormed

variable {R E F : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module R E] [Module R F]

/-- A linear isometry restricts to a map of the corresponding unit spheres. -/
def unitSphereMap (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨f x, f.map_zero ▸ f.isometry.mapsTo_sphere 0 1 x.property⟩

@[simp]
theorem coe_unitSphereMap_apply (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    (f.unitSphereMap x : F) = f x :=
  (rfl)

/-- The restriction of a linear isometry to the unit spheres is an isometry. -/
theorem isometry_unitSphereMap (f : E →ₗᵢ[R] F) : Isometry f.unitSphereMap :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq]

/-- The restriction of a linear isometry to the unit spheres is continuous. -/
theorem continuous_unitSphereMap (f : E →ₗᵢ[R] F) : Continuous f.unitSphereMap :=
  f.isometry_unitSphereMap.continuous

/-- The restriction of a linear isometry to the unit spheres commutes with the antipodal map. -/
@[simp]
theorem unitSphereMap_neg (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    f.unitSphereMap (-x) = -f.unitSphereMap x :=
  Subtype.ext <| by simp

end Seminormed

section Normed

variable {R E F : Type*} [Semiring R]
variable [NormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module R E] [Module R F]

end Normed

section InnerProduct

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

end InnerProduct

end LinearIsometry

namespace LinearIsometryEquiv

section Seminormed

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]

end Seminormed

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end NormedField

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

end InnerProduct

end LinearIsometryEquiv

namespace TauCeti

namespace LinearMap

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommMonoid F] [Module ℝ F]

end Normed

end LinearMap

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Sphere

end TauCeti
