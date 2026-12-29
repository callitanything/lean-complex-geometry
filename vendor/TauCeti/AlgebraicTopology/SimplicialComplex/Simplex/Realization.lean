/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialComplex/Simplex/Realization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

import Mathlib.Analysis.Normed.Module.RCLike.Real

public import Mathlib.Analysis.Convex.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Realizations of finite simplices

This file compares the closed coordinate simplex on any finite vertex set, including the empty
set, with Mathlib's standard simplex on that set. It also identifies the geometric realization of
any closed simplex in an ambient weak realization with its coordinate simplex, preserving
barycentric coordinates in both directions. This works even in infinite ambient complexes.
Finally, it compares the realization of
the full abstract complex on a finite vertex type with Mathlib's standard simplex of barycentric
coordinate functions. Specializing to two
vertices gives a homeomorphism from the standard one-simplex to the unit interval. Its boundary,
the bottom abstract complex on `Fin 2`, is then identified with the unit zero-sphere.

The realization of the boundary of the standard `(n + 1)`-simplex is homeomorphic to the unit
`n`-sphere (`Simplex.BoundarySphere`); `realizationOneSimplexBoundaryHomeomorphSphereZero` is a
direct proof of the case `n = 0`, with the sphere taken in `ℝ`. The interval identification also
supplies the standard topological model for the simplicial interval used in the product-and-collapse
formulation of Zeeman's conjecture (`Zeeman`).

The barycentric simplex uses Mathlib's `Convexity.StdSimplex`, and its homeomorphism with the
unit interval is Mathlib's `Convexity.StdSimplex.homeomorphI`. The zero-sphere identification is
the elementary equivalence between its two points and `Fin 2`.

## Main results

* `Finset.standardSimplexHomeomorph`: a closed coordinate simplex is homeomorphic to Mathlib's
  standard simplex on its finite vertex set.
* `AbstractSimplicialComplex.instLocallyPathConnectedSpaceStandardSimplex`: every closed
  coordinate simplex is locally path-connected.
* `realizationTopHomeomorphStdSimplex`: the full complex realizes to Mathlib's standard simplex.
* `range_realization_coe_top`, `range_realization_coe_standardSuccSimplexBoundary`: the coordinate
  vectors of the realizations of the full complex and of the boundary of a standard simplex.
* `realizationOneSimplexHomeomorphUnitInterval`: the standard one-simplex realizes to `[0, 1]`.
* `realizationOneSimplexBoundaryHomeomorphSphereZero`: its boundary realizes to `S⁰`.
-/

public section

noncomputable section

open Metric Set TauCeti.SetLike

namespace Finset

open AbstractSimplicialComplex

variable {α : Type*} {σ : Finset α}

attribute [local instance] Classical.decEq

section LinearCombination

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

end LinearCombination

end Finset

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

variable [Fintype ι] [Nonempty ι]

private theorem univ_mem_top : (Finset.univ : Finset ι) ∈ (⊤ : AbstractSimplicialComplex ι) :=
  Finset.univ_nonempty

private def topFace : Face (⊤ : AbstractSimplicialComplex ι) :=
  ⟨Finset.univ, univ_mem_top⟩

/-- The realization of the full abstract complex on a finite vertex type is homeomorphic to
Mathlib's standard simplex of nonnegative coordinate functions summing to one. -/
noncomputable def realizationTopHomeomorphStdSimplex :
    Realization (⊤ : AbstractSimplicialComplex ι) ≃ₜ Convexity.StdSimplex ℝ ι where
  toFun x := by
    refine ⟨x.val, fun i => ?_, ?_⟩ <;>
      let y : StandardSimplex (carrier (⊤ : AbstractSimplicialComplex ι) x).val :=
        ⟨x.val, mem_convexHull_carrier _ x⟩
    · exact StandardSimplex.nonneg y i
    · exact StandardSimplex.sum_eq_one y
  invFun x :=
    faceInclusion (⊤ : AbstractSimplicialComplex ι)
      (topFace (ι := ι))
      ⟨x.weights, by
        rw [Finset.coe_image, mem_standardSimplex_iff]
        exact ⟨x.weights_nonneg, x.total, Finset.subset_univ _⟩⟩
  left_inv x := Subtype.ext (faceInclusion_val _ _ _)
  right_inv x := Convexity.StdSimplex.ext (faceInclusion_val _ _ _)
  continuous_toFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    apply continuous_pi
    intro i
    apply continuous_iff_faceInclusion.2
    intro σ
    exact ((continuous_apply i).comp
      (continuous_induced_dom :
        Continuous (fun y : StandardSimplex σ.val => (y.val : ι → ℝ)))).congr fun y => by
          exact congrArg (fun z : ι →₀ ℝ => z i) (faceInclusion_val _ _ y).symm
  continuous_invFun := by
    apply (continuous_faceInclusion (⊤ : AbstractSimplicialComplex ι)
      (topFace (ι := ι))).comp
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i

/-- The full-complex realization homeomorphism reads the same barycentric coordinates. -/
@[simp]
theorem realizationTopHomeomorphStdSimplex_apply (x : Realization
    (⊤ : AbstractSimplicialComplex ι)) (i : ι) :
    (realizationTopHomeomorphStdSimplex x).weights i = x.val i := by
  rfl

/-- The inverse full-complex realization homeomorphism has the prescribed barycentric
coordinates. -/
@[simp]
theorem realizationTopHomeomorphStdSimplex_symm_apply_val (x : Convexity.StdSimplex ℝ ι) (i : ι) :
    (realizationTopHomeomorphStdSimplex.symm x : ι →₀ ℝ) i = x.weights i := by
  rw [realizationTopHomeomorphStdSimplex]
  exact congrArg (fun z : ι →₀ ℝ => z i)
    (faceInclusion_val (⊤ : AbstractSimplicialComplex ι)
      (topFace (ι := ι)) _)

end AbstractSimplicialComplex
