/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Flow/Complete.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.CompactSupport
import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.PartitionOfUnity.Basic

/-!
# Complete vector fields

A vector field is complete when every maximal integral curve is defined for all real time.
This file expresses completeness through the joint maximal-flow domain and relates it to the
pointwise maximal intervals and to the existence of global integral curves.

Compactly supported `C¹` vector fields on boundaryless Banach manifolds are complete. In
particular, every `C¹` vector field on a compact boundaryless Banach manifold is complete. So is
every `C¹` vector field admitting a proper map that is constant along its integral curves, such
as a Hamiltonian vector field with a proper family of first integrals, and every `C¹` vector
field along which a proper real function changes at a bounded rate. These criteria
make completeness available without choosing a global flow or assuming finite dimensionality.

## Main declarations

* `TauCeti.IsCompleteVectorField`: the maximal flow is defined at every time and point, with
  eliminators `IsCompleteVectorField.flowDomain_eq_univ`, `IsCompleteVectorField.mem_flowDomain`,
  and `IsCompleteVectorField.mem_maximalIntegralCurveInterval`.
* `TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval`: completeness in terms of
  pointwise maximal intervals.
* `TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve`: a global integral curve
  through every point makes a vector field complete, with no regularity assumption.
* `TauCeti.isCompleteVectorField_iff_exists_isMIntegralCurve`: completeness in terms of global
  integral curves through every point.
* `TauCeti.flowOf_flowOf_neg`: for a complete field the time-`(-t)` map of the maximal flow inverts
  the time-`t` map, so (`TauCeti.flowOf_surjective`) the time-`t` map is surjective.
* `TauCeti.flowOf_flowOf_eq_flowOf_iff`: for a complete field, the points of a trajectory share
  their return times.
* `TauCeti.isCompleteVectorField_of_exists_isMIntegralCurveOn`: the uniform-time completeness
  criterion.
* `TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`: compactly supported fields are
  complete.
* `TauCeti.isCompleteVectorField_of_compactSpace`: fields on compact manifolds are complete.
* `TauCeti.isCompleteVectorField_of_isCompact_preimage_singleton`,
  `TauCeti.isCompleteVectorField_of_isProperMap`: fields whose maximal integral curves stay in
  the compact fibres of a map, for instance of a proper map, are complete.
* `TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`: a field `v` is complete when
  some proper real function `f` has bounded derivative `|df(v)| ≤ C` along it, with no
  completeness assumption on the model space.
* `IsCompact.exists_isCompleteVectorField_eventuallyEq`: a `C^n` field given on an open set agrees
  near a compact subset with a complete `C^n` field on the whole manifold, which is a multiple
  `c • v`, `c ∈ [0, 1]`, of it at every point.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.16.
* Winston Yin, `Mathlib.Geometry.Manifold.IntegralCurve.UniformTime`, whose
  `exists_isMIntegralCurve_of_isMIntegralCurveOn` supplies the uniform-time criterion.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A vector field is complete when its maximal flow is defined at every time and point. -/
def IsCompleteVectorField (v : (x : M) → TangentSpace I x) : Prop :=
  flowDomain v = univ

namespace IsCompleteVectorField

/-- The maximal-flow domain of a complete vector field is all of `ℝ × M`. This is the defining
property, named so that it can be used for rewriting. -/
theorem flowDomain_eq_univ {v : (x : M) → TangentSpace I x} (hv : IsCompleteVectorField v) :
    flowDomain v = univ :=
  hv

/-- Every time and point lie in the maximal-flow domain of a complete vector field. -/
theorem mem_flowDomain {v : (x : M) → TangentSpace I x} (hv : IsCompleteVectorField v)
    (t : ℝ) (x : M) : (t, x) ∈ flowDomain v :=
  hv.flowDomain_eq_univ ▸ mem_univ _

/-- Every time lies in each maximal interval of a complete vector field. -/
theorem mem_maximalIntegralCurveInterval {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (x : M) (t : ℝ) : t ∈ maximalIntegralCurveInterval v x :=
  TauCeti.mem_flowDomain.mp (hv.mem_flowDomain t x)

end IsCompleteVectorField

/-- A vector field is complete precisely when every pointwise maximal interval is all of `ℝ`. -/
theorem isCompleteVectorField_iff_maximalIntegralCurveInterval
    {v : (x : M) → TangentSpace I x} :
    IsCompleteVectorField v ↔ ∀ x, maximalIntegralCurveInterval v x = univ := by
  rw [IsCompleteVectorField, Set.eq_univ_iff_forall]
  constructor
  · intro h x
    apply Set.eq_univ_iff_forall.mpr
    intro t
    exact mem_flowDomain.mp (h (t, x))
  · intro h p
    exact mem_flowDomain.mpr (Set.eq_univ_iff_forall.mp (h p.2) p.1)

namespace IsCompleteVectorField

/-- Every pointwise maximal interval of a complete vector field is all of `ℝ`. -/
theorem maximalIntegralCurveInterval_eq_univ {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (x : M) :
    maximalIntegralCurveInterval v x = univ :=
  isCompleteVectorField_iff_maximalIntegralCurveInterval.mp hv x

end IsCompleteVectorField

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]

namespace IsCompleteVectorField

end IsCompleteVectorField

variable [CompleteSpace E]

/-- A `C¹` vector field that vanishes outside a compact set is complete. -/
theorem isCompleteVectorField_of_isCompact_of_eq_zero_off {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hvK : ∀ x ∉ K, v x = 0) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  exact fun x ↦ maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv (hK.insert x)
    (mapsTo_maximalIntegralCurve_insert_of_eq_zero_off hv hvK)

end TauCeti
