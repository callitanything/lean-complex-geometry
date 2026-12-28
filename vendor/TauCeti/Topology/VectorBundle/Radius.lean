/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Radius.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Small fibre discs near the zero section

An open neighbourhood of the zero section in a continuous real Riemannian vector bundle
contains discs of a fixed positive radius over a neighbourhood of each base point. The
radius is measured in the fibre metric, rather than in a chosen trivialization. This local
uniformity permits continuous or smooth selection of a radius on the whole base, even when
the bundle is nontrivial and the base is noncompact. Over a compact subset of the base, a single
positive radius works at every point.

The small-radius results use Sébastien Gouëzel's `eventually_norm_trivializationAt_lt` to
compare the fibre norm with coordinates in a bundle chart, without finite-dimensionality.
The prescribed-radius result uses compact closed discs in finite-dimensional fibres over
a locally compact Hausdorff base.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24,
the shrinking step in the tubular neighbourhood theorem.

## Main results

* `IsOpen.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  neighbourhood of a base point.
* `IsOpen.eventually_forall_norm_le_subset_bundle`: a prescribed closed fibre disc stays in
  an open set as its base point varies nearby.
* `IsCompact.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  compact subset of the base.
-/

public section

open Bundle Filter Set Topology

variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]
  [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]

namespace IsOpen

/-- Near each point of the base, a neighbourhood of the zero section contains all fibre
vectors of sufficiently small norm, with one positive bound valid throughout that neighbourhood.
No compactness or finite-dimensionality is required. -/
theorem exists_pos_forall_norm_le_subset_bundle {U : Set (TotalSpace F V)} (hU : IsOpen U)
    {b : B} (hzero : zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ‖v‖ ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U := by
  let e := trivializationAt F V b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hchart : IsOpen (e '' (e.source ∩ U)) :=
    e.toOpenPartialHomeomorph.isOpen_image_source_inter hU
  have hzerochart : (b, (0 : F)) ∈ e '' (e.source ∩ U) := by
    rw [← e.zeroSection ℝ hb]
    exact mem_image_of_mem e ⟨e.mem_source.mpr hb, hzero⟩
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_nhds_prod_iff.mp (hchart.mem_nhds hzerochart)
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt F V b
  refine ⟨δ / (2 * C), by positivity, ?_⟩
  filter_upwards [hA, e.open_baseSet.mem_nhds hb, hbound] with y hy hybase hybound
  intro v hv
  have hcoord : ‖(e ⟨y, v⟩).2‖ < δ := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hybase]
    calc
      ‖e.continuousLinearMapAt ℝ y v‖ ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ :=
        (e.continuousLinearMapAt ℝ y).le_opNorm v
      _ ≤ C * (δ / (2 * C)) :=
        mul_le_mul hybound.le hv (norm_nonneg _) hC.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have himage : e ⟨y, v⟩ ∈ e '' (e.source ∩ U) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hybase v]
    exact hAD ⟨hy, hδD (mem_ball_zero_iff.mpr hcoord)⟩
  obtain ⟨p, ⟨hpsource, hpU⟩, hp⟩ := himage
  exact e.injOn hpsource (e.mem_source.mpr hybase) hp ▸ hpU

end IsOpen

namespace IsCompact

end IsCompact
