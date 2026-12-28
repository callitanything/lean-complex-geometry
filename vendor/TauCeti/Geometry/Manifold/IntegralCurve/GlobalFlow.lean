/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/IntegralCurve/GlobalFlow.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The flow of a complete vector field

A `C¹` vector field `v` on a boundaryless manifold is **complete** when its maximal integral curves
are all defined for all time. Its maximal integral curves then assemble into a flow of `ℝ` on the
manifold, and this file packages them as a Mathlib `Flow`. Every `C¹` vector field on a compact
boundaryless manifold is complete (`isCompleteVectorField_of_compactSpace`).

A field that is not complete may still have maximal integral curves through the points of a set `K`
that are defined for all time and stay in `K`. These curves then form a flow of `ℝ` on `K`
(`TauCeti.globalFlowOn`), to which the topological dynamics of Mathlib's `Flow` applies; a typical
use is a compact invariant region of a field that blows up elsewhere, such as the slab
`M × [0, 1]` of a continuation field on `M × ℝ`.

## Main declarations

* `TauCeti.globalFlow`: the flow of a complete `C¹` vector field;
  `TauCeti.flowOf_eq_globalFlow`: it agrees with the maximal flow `flowOf`.
* `TauCeti.isMIntegralCurve_globalFlow`: its orbits are integral curves of the field.
* `TauCeti.apply_globalFlow_eq_sub`: a function `f` with `df(v) = -1` on a band decreases at unit
  speed along the flow while the flow stays in the band;
  `TauCeti.apply_globalFlow_eq_sub_of_forall_mem`: the same forward or backward up to a time `s`,
  along a flow line staying where `df(v) = -1` between `0` and `s`.
* `TauCeti.globalFlow_eq_of_isMIntegralCurve`: every integral curve is an orbit;
  `TauCeti.eqOn_globalFlow_of_isMIntegralCurveOn`: an integral curve on a preconnected set of
  times containing `0` agrees there with the orbit through its value at `0`.
* `TauCeti.forall_globalFlow_eq_self_iff`, `TauCeti.exists_globalFlow_ne_self`: a point is fixed at
  all times exactly when the field vanishes there.
* `TauCeti.contMDiff_globalFlow_uncurry`: for a complete `C^n` field, the flow is jointly `C^n` in
  time and space.
* `TauCeti.mfderiv_globalFlow_apply_self`: the differential of the time-`t` map preserves the
  field.
* `TauCeti.globalFlowDiffeomorph`: for a complete `C^n` field, the time-`t` map is a `C^n`
  diffeomorphism; `TauCeti.globalFlowDiffeomorph_symm_apply`: its inverse is the time-`(-t)` map.
* `TauCeti.globalFlowDiffeomorphHom`: the flow as a homomorphism from the additive group `ℝ` to
  the group of `C^n` self-diffeomorphisms.
* `TauCeti.globalFlowOn`: the flow on a set `K` of a field that need not be complete, when its
  maximal integral curves through `K` are defined for all time and stay in `K`;
  `TauCeti.coe_globalFlowOn_apply`: it is the maximal integral curve, read in `K`;
  `TauCeti.globalFlowOn_eq_restrict`: for a complete field it is the restriction of `globalFlow`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, Springer, 2012, Theorems 9.12 and 9.16.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}

/-- The flow of a complete `C¹` vector field: `globalFlow v hv hcomplete t x` is the value at time
`t` of the integral curve of `v` through `x`. -/
noncomputable def globalFlow (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) : Flow ℝ M where
  toFun t x := maximalIntegralCurve v x t
  cont' := by
    have h := contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv
    rw [maximalIntegralCurveFlowDomain_eq_univ
      hcomplete.maximalIntegralCurveInterval_eq_univ, contMDiffOn_univ] at h
    exact h.continuous.comp continuous_swap
  map_add' t₁ t₂ x := by
    rw [add_comm, maximalIntegralCurve_add hv (hcomplete.mem_maximalIntegralCurveInterval _ _)
      (hcomplete.mem_maximalIntegralCurveInterval _ _)]
  map_zero' x := maximalIntegralCurve_zero

variable (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v)
include hv hcomplete

/-- The flow at time `t` is the maximal integral curve at time `t`. -/
@[simp]
theorem globalFlow_apply (t : ℝ) (x : M) :
    globalFlow v hv hcomplete t x = maximalIntegralCurve v x t := by
  rw [globalFlow]

/-- The orbits of the flow are integral curves of the field. -/
theorem isMIntegralCurve_globalFlow (x : M) :
    IsMIntegralCurve (fun t ↦ globalFlow v hv hcomplete t x) v := by
  simp only [globalFlow_apply]
  exact isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv
    (hcomplete.maximalIntegralCurveInterval_eq_univ x)

omit hv in
/-- The flow of a complete `C^n` vector field, `1 ≤ n`, is jointly `C^n` in time and space. -/
theorem contMDiff_globalFlow_uncurry {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n
      (fun p : ℝ × M ↦ globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete p.1 p.2) := by
  have h := contMDiffOn_maximalIntegralCurve hn hvn
  rw [maximalIntegralCurveFlowDomain_eq_univ
    hcomplete.maximalIntegralCurveInterval_eq_univ, contMDiffOn_univ] at h
  simp only [globalFlow_apply]
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

end TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {K : Set M}

variable (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hK : ∀ x ∈ K, maximalIntegralCurveInterval v x = univ)
  (hKv : ∀ x ∈ K, ∀ t, maximalIntegralCurve v x t ∈ K)

end TauCeti
