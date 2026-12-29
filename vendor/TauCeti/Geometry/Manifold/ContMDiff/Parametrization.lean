/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Parametrization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless

/-!
# Globally defined differentiable local parametrizations

Every point of a finite-dimensional boundaryless real `C^n` manifold lies in the image of a
`C^n` parametrization defined on an entire Cartesian space, with `C^n` inverse on its image,
for every finite order or smoothness order `n ≤ ∞`.
These parametrizations allow continuity and smoothness to be tested on globally defined plots,
without requiring a chart inverse to extend beyond its domain.
In particular, every point of a finite-dimensional boundaryless real manifold, on any boundaryless
model, has an open neighbourhood homeomorphic to `ℝᵐ`
(`TauCeti.exists_isOpen_mem_nonempty_homeomorph_euclideanSpace`).

The construction uses Mathlib's `OpenPartialHomeomorph.univBall` and `toEuclidean` to shrink
an ordinary manifold chart.

When the model space `F` is itself a real inner product space, no change of coordinates is needed:
every point of a boundaryless `C^n` manifold modelled on `F` is the centre of a coordinate ball, an
open embedding `F → N` which is a `C^n` local diffeomorphism
(`TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph`).

For an arbitrary model with corners, every interior point of a finite-dimensional real `C^n`
manifold has an open neighbourhood `C^n`-diffeomorphic to the Euclidean space of the same
dimension (`TauCeti.exists_opens_diffeomorph_euclideanSpace`). Such Euclidean neighbourhoods let
invariants computed on `ℝⁿ` be transported to small open subsets of a manifold.
-/

public noncomputable section

open Set Function Metric
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ∞} [IsManifold 𝓘(ℝ, E) n M]

section CoordinateBall

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) n N]

end CoordinateBall

section EuclideanNeighbourhood

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I n N]

/-- **Euclidean neighbourhoods.** An interior point `x` of a finite-dimensional real `C^n` manifold
with corners, for `n ≤ ∞`, has an open neighbourhood which is `C^n`-diffeomorphic to the Euclidean
space of the same dimension. -/
theorem exists_opens_diffeomorph_euclideanSpace {x : N} (hx : I.IsInteriorPoint x) :
    ∃ U : TopologicalSpace.Opens N, x ∈ U ∧
      Nonempty (U ≃ₘ^n⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  -- The extended chart at `x`, followed by a linear equivalence with Euclidean space, maps a
  -- neighbourhood of `x` onto a ball, which `univBall` identifies with the whole space.
  let L := toEuclidean (E := E)
  set c := extChartAt I x
  -- A ball about `L (c x)` whose preimage under `L` lies in the target of the chart.
  have hT : L.symm ⁻¹' c.target ∈ 𝓝 (L (c x)) := by
    refine L.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hT
  let b := OpenPartialHomeomorph.univBall (L (c x)) r
  have hb (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : b v ∈ ball (L (c x)) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source (by simp [b])
  have hbT (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : L.symm (b v) ∈ c.target :=
    hball (hb v)
  let U : TopologicalSpace.Opens N :=
    ⟨c.source ∩ c ⁻¹' (L ⁻¹' ball (L (c x)) r),
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        (isOpen_ball.preimage L.continuous)⟩
  have hU (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : c.symm (L.symm (b v)) ∈ U := by
    refine ⟨c.map_target (hbT v), ?_⟩
    simp only [mem_preimage, c.right_inv (hbT v), ContinuousLinearEquiv.apply_symm_apply]
    exact hb v
  refine ⟨U, ⟨mem_extChartAt_source x, mem_ball_self hr⟩, ⟨
    { toFun := fun u ↦ b.symm (L (c u))
      invFun := fun v ↦ ⟨c.symm (L.symm (b v)), hU v⟩
      left_inv := fun u ↦ Subtype.ext ?_
      right_inv := fun v ↦ ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }⟩⟩
  · have hu : L (c u) ∈ b.target := by
      rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact u.property.2
    simp only [b.right_inv hu, ContinuousLinearEquiv.symm_apply_apply]
    exact c.left_inv u.property.1
  · simp only [c.right_inv (hbT v), ContinuousLinearEquiv.apply_symm_apply]
    exact b.left_inv (by simp [b])
  · have hf : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) n
        (fun y ↦ b.symm (L (c y))) U :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
        (L.contDiff.contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt (x := x)).mono fun y hy ↦ by
            rw [← extChartAt_source I]
            exact hy.1))
        fun y hy ↦ hy.2
    exact hf.comp_contMDiff contMDiff_subtypeVal fun u ↦ u.property
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contMDiffOn_extChartAt_symm x).comp_contMDiff
      (L.symm.contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contMDiff hbT

end EuclideanNeighbourhood

end TauCeti
