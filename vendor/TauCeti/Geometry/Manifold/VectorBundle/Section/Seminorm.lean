/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Seminorm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
public import TauCeti.Geometry.Manifold.ContMDiffMap.CLMApply
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Compact chart seminorms for bundle sections

A smooth bundle trivialization sends sections to vector-valued maps on its base set.
Composing this linear coordinate map with `ContMDiffMap.chartDerivativeSeminorm` and
`ContMDiffMap.chartCkSeminorm` gives the compact chart/frame seminorms of sections
(`Bundle.Trivialization.chartDerivativeSeminorm`, `Bundle.Trivialization.chartCkSeminorm`),
with each derivative seminorm of order `m ≤ k` bounded by the `C^k` seminorm
(`Bundle.Trivialization.chartDerivativeSeminorm_le_chartCkSeminorm`).
These measure the actual coordinate derivatives, including order zero, without requiring
an ambient norm on the fibres or choosing a connection. They supply the local controls
used in smooth-section and compactly supported test-section topologies. On a compact overlap
of two smooth trivializations and inherited charts, the combined Leibniz and Faà di Bruno
estimate bounds the `C^k` seminorm in one frame and chart by a constant multiple of the `C^k`
seminorm in the other (`Bundle.Trivialization.exists_chartCkSeminorm_le_coordChange`).
The chart jet of the coefficients at a single coordinate point is the linear map
`Bundle.Trivialization.frameJetAt`.
At the centre of a chart on an open subset, an interior point, these chart jets are the
ordinary derivatives of the coefficients read in the ambient chart
(`Bundle.Trivialization.chartIteratedFDeriv_frameCoordinates_self`).

The construction allows finite and infinite regularity, manifolds with corners, and
arbitrary normed model fibres. No topology on the section space is installed here.
-/

public section

noncomputable section

open Set TopologicalSpace Bundle Filter Topology
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  {U : Opens M} (hU : (U : Set M) ⊆ e.baseSet)

/-- The coefficients of a section in a smooth bundle trivialization, on an open subset of
its base set, as a linear map to native vector-valued smooth maps. -/
def frameCoordinates : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] C^n⟮I, U; 𝓘(𝕜, F), F⟯ where
  toFun s := ⟨fun x => (e ⟨(x : M), s x⟩).2, fun x =>
    (contMDiffAt_subtype_iff (f := fun y => (e ⟨y, s y⟩).2)).mpr
      ((e.contMDiffAt_section_iff (hU x.property)).mp (s.contMDiff x))⟩
  map_add' s t := by
    ext x
    -- Unpack the bundled maps before applying fibrewise linearity.
    change (e ⟨(x : M), s x + t x⟩).2 = (e ⟨(x : M), s x⟩).2 +
      (e ⟨(x : M), t x⟩).2
    simp only [← e.continuousLinearMapAt_apply_of_mem 𝕜 (hU x.property), map_add]
  map_smul' c s := by
    ext x
    -- Unpack the bundled maps before applying fibrewise linearity.
    change (e ⟨(x : M), c • s x⟩).2 = c • (e ⟨(x : M), s x⟩).2
    simp only [← e.continuousLinearMapAt_apply_of_mem 𝕜 (hU x.property), map_smul]

/-- Frame coordinates are the fibre component of the given trivialization. -/
@[simp]
theorem frameCoordinates_apply (s : Cₛ^n⟮I; F, V⟯) (x : U) :
    frameCoordinates e hU s x = (e ⟨(x : M), s x⟩).2 :=
  (rfl)

/-- Equality of frame coordinates at a point is equality of section values there. -/
theorem frameCoordinates_eq_iff (s t : Cₛ^n⟮I; F, V⟯) (x : U) :
    frameCoordinates e hU s x = frameCoordinates e hU t x ↔ s x = t x := by
  constructor
  · intro h
    rw [frameCoordinates_apply, frameCoordinates_apply] at h
    simpa only [e.symm_apply_apply_mk (hU x.property)] using congrArg (e.symm x) h
  · intro h
    simp only [frameCoordinates_apply, h]

variable [IsManifold I n M]

/-- The chart derivative of order `m` of the frame coefficients of a section, in the chart of `U`
at `x`, evaluated at the coordinate point `z`. -/
def frameJetAt (x : U) (m : ℕ) (hm : m ≤ n) (z : (extChartAt I x).target) :
    Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] E [×m]→L[𝕜] F :=
  (ContinuousMap.evalCLM 𝕜 z).toLinearMap ∘ₗ
    ContMDiffMap.chartIteratedFDerivLinearMap x m hm ∘ₗ frameCoordinates e hU

/-- The pointwise frame jet is the chart derivative of the frame coefficients at that point. -/
@[simp]
theorem frameJetAt_apply (x : U) (m : ℕ) (hm : m ≤ n) (z : (extChartAt I x).target)
    (s : Cₛ^n⟮I; F, V⟯) :
    frameJetAt e hU x m hm z s =
      ContMDiffMap.chartIteratedFDeriv (frameCoordinates e hU s) x m hm z := by
  simp only [frameJetAt, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousMap.evalCLM_apply]
  exact congrArg (· z) (ContMDiffMap.chartIteratedFDerivLinearMap_apply (I := I) x m hm
    (frameCoordinates e hU s))

/-- At the centre of a chart of an open subset `U` of the base set of a trivialization `e`, if the
centre is an interior point, the chart derivatives of the frame coefficients of a section are the
ordinary derivatives of the frame coefficients read in the ambient chart. -/
theorem chartIteratedFDeriv_frameCoordinates_self (s : Cₛ^n⟮I; F, V⟯) (x : U) (k : ℕ)
    (hk : k ≤ n) (hx : I.IsInteriorPoint (x : M)) :
    ContMDiffMap.chartIteratedFDeriv (frameCoordinates e hU s) x k hk
        ⟨extChartAt I x x, mem_extChartAt_target x⟩ =
      iteratedFDeriv 𝕜 k ((fun y ↦ (e ⟨y, s y⟩).2) ∘ (extChartAt I (x : M)).symm)
        (extChartAt I (x : M) x) := by
  -- The chart of `U` at `x` is the subtype restriction of the ambient chart at `x`, so both send
  -- `x` to the same coordinates by definition.
  have hpt : (extChartAt I x x : E) = extChartAt I (x : M) x := rfl
  have hf : ⇑(frameCoordinates e hU s) = (fun y ↦ (e ⟨y, s y⟩).2) ∘ Subtype.val :=
    funext (frameCoordinates_apply e hU s)
  have h := congrFun (ContMDiffMap.ftaylorSeriesWithin_restrict_extChartAt (I := I)
    (fun y ↦ (e ⟨y, s y⟩).2) U x (mem_extChartAt_target x)) k
  simp only [ftaylorSeriesWithin] at h
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, hf, h, hpt,
    iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.2
      (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx))),
    iteratedFDerivWithin_univ]

/-- The supremum seminorm of the derivative of order `m` in a source chart and bundle frame,
restricted to a compact coordinate set. -/
def chartDerivativeSeminorm (x : U) (K : Compacts (extChartAt I x).target)
    (m : ℕ) (hm : m ≤ n) : Seminorm 𝕜 Cₛ^n⟮I; F, V⟯ :=
  (ContMDiffMap.chartDerivativeSeminorm x K m hm).comp (frameCoordinates e hU)

/-- The section seminorm is the norm of its actual frame-coordinate jet on the compact set. -/
theorem chartDerivativeSeminorm_apply (x : U) (K : Compacts (extChartAt I x).target)
    (m : ℕ) (hm : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) :
    chartDerivativeSeminorm e hU x K m hm s =
      ‖(ContMDiffMap.chartIteratedFDeriv (frameCoordinates e hU s) x m hm).restrict K‖ := by
  rw [chartDerivativeSeminorm, Seminorm.comp_apply, ContMDiffMap.chartDerivativeSeminorm_apply]

end Bundle.Trivialization
