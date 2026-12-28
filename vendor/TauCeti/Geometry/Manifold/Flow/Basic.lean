/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Flow/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Group.ZMultiples

/-!
# The maximal flow of a vector field

This file presents Tau Ceti's maximal integral curves as a partial flow whose arguments are ordered
as time followed by initial point.  The domain and value are adapters for
`maximalIntegralCurveFlowDomain` and `maximalIntegralCurve`, not independent constructions.  The
domain-aware group law records both the value equation and the condition that the composite time
remains in the interval of existence.

For complete normed model spaces, the existing smooth-dependence theorem for maximal integral
curves gives joint openness of the domain and joint smoothness of the flow, so flowing a `C^n`
family of points for a `C^n` family of times is again `C^n`.  At time zero, the derivative of the
flow is the field in the time direction and the identity in the space directions, so flowing for a
time `τ` vanishing at `x` has derivative `w ↦ w + dτ_x(w) • v x` at `x`.  Along a trajectory, a
function changes at the rate of its derivative in the direction of the vector field.  The escape
theorem says that a maximal trajectory approaching a finite right endpoint eventually leaves every
compact set.

## Main declarations

* `TauCeti.flowDomain`: the domain of the maximal flow, in `(time, point)` order.
* `TauCeti.flowOf`: the maximal flow, total with junk values outside `flowDomain`, recorded by
  `TauCeti.flowOf_of_notMem`.
* `TauCeti.ordConnected_setOf_mem_flowDomain`: the times of the flow through a point form an
  interval, and `TauCeti.isLUB_setOf_mem_flowDomain_of_notMem` identifies a finite right endpoint.
* `TauCeti.isMIntegralCurveAt_flowOf`: a trajectory is an integral curve near every time in its
  domain.
* `TauCeti.mfderiv_flowOf_trajectory_apply`, `TauCeti.mfderiv_flowOf_trajectory_zero_apply`: the
  derivative of a trajectory is the field.
* `TauCeti.hasDerivAt_comp_flowOf`: the time derivative of a function along a trajectory.
* `TauCeti.lt_apply_flowOf_of_le_apply`, `TauCeti.apply_flowOf_lt_of_apply_le`: a trajectory
  crosses a level transverse to the field only in the direction of the field.
* `TauCeti.flowOf_add`: the domain-aware group law, and `TauCeti.mem_flowDomain_flowOf_iff`, the
  times of the flow through a point of a trajectory.
* `TauCeti.mem_flowDomain_flowOf_and_flowOf_eq_add`: splitting a trajectory at an intermediate
  time.
* `TauCeti.flowOf_neg_flowOf`: flowing backwards undoes flowing forwards.
* `TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`: a trajectory with a nonzero return time is
  defined for all real time, and (`TauCeti.periodic_flowOf_of_flowOf_eq`) is periodic with that
  period.
* `TauCeti.exists_natCast_mul_eq_of_flowOf_eq`: the positive return times of a point of least
  period `T₀` are the positive multiples of `T₀`.
* `TauCeti.flowOf_ne_flowOf_of_lt`: a trajectory that does not return to its base point on
  `(0, T₀)` has no self-intersections on `(0, T₀]`.
* `TauCeti.isOpen_flowDomain`: openness of the domain for complete model spaces.
* `TauCeti.contMDiffOn_flowOf`: joint regularity of the flow for complete model spaces.
* `TauCeti.contMDiffAt_flowOf_comp`: flowing `C^n` families of points for `C^n` families of times.
* `TauCeti.mdifferentiableAt_flowOf_prod`, `TauCeti.mdifferentiableAt_flowOf_apply`: joint
  differentiability of the maximal flow and differentiability of its time-`t` maps.
* `TauCeti.isOpen_setOf_mem_flowDomain`: the parameters of a continuous family of times and
  points at which the flow is defined form an open set, and
  `TauCeti.isOpen_setOf_mem_flowDomain_and_flowOf_mem` the times and points whose trajectory is
  defined and in a given open set.
* `TauCeti.exists_nullhomotopic_flowOf_comp`: flowing a nullhomotopic map, for times at which the
  flow stays in a set `W`, gives a map nullhomotopic in `W`.
* `TauCeti.mfderiv_flowOf_zero_apply`: the derivative of the flow at time zero.
* `TauCeti.mfderiv_flowOf_zero_apply_eq_self`, `TauCeti.mfderiv_flowOf_zero_eq_one`: the spatial
  derivative of the time-zero flow map is the identity.
* `TauCeti.hasMFDerivAt_flowOf_comp_of_eq_zero`: the derivative of flowing for a time that
  vanishes at the base point.
* `TauCeti.mfderiv_flowOf_comp_apply`: the differential of `(t, s) ↦ φₜ(f s)`.
* `TauCeti.mfderiv_flowOf_comp_prodMk_apply`: the differential of `y ↦ φ_{τ y}(f y)`.
* `TauCeti.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq`: a function that the flow rescales by
  `e^s` is differentiated to itself by the field, and
  `TauCeti.mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add`: a function that the flow
  translates at unit speed has derivative `1` along the field, so
  (`TauCeti.isRegularValue_of_apply_flowOf_eq_add`) the values it is translated through are
  regular.
* `TauCeti.mem_flowDomain_and_apply_flowOf_eq_add`: a flow that sweeps the levels of a function
  out of a map translates the function, and
  `TauCeti.range_mfderiv_eq_ker_and_mvfderiv_apply_eq_one`: the tangent images of the map it
  sweeps them out of are then the kernels of the differential of the function, and the field is
  transverse to them.
* `TauCeti.mfderiv_flowOf_apply_self`: the differential of the time-`t` map carries the field to
  itself.
* `TauCeti.mfderiv_flowOf_add_apply`: the differential of the composition of two local flow maps.
* `TauCeti.mfderiv_flowOf_neg_mfderiv_flowOf_apply`,
  `TauCeti.mfderiv_flowOf_mfderiv_flowOf_neg_apply`: the differential of the time-`(-t)` map at
  `φₜ x` is a two-sided inverse of the differential of the time-`t` map at `x`, so the latter is
  bijective (`TauCeti.bijective_mfderiv_flowOf`), even for incomplete fields.
* `TauCeti.exists_pos_period_le_nhds_flowOf`: positive return times near a point where the field
  is nonzero are bounded away from zero.
* `TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`: a point of nonzero velocity
  that returns to itself has a least positive return time.
* `TauCeti.eventually_flowOf_notMem`: escape from compact sets at a finite right endpoint.
* `TauCeti.mem_flowDomain_of_isCompact_of_mapsTo`: a trajectory that stays in a compact set on
  `[0, t)` is defined at time `t`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9.
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Adapter definitions and unconditional properties -/

/-- The domain of the maximal flow in `(time, point)` order.  This is
`maximalIntegralCurveFlowDomain` transported by `Prod.swap`. -/
def flowDomain (v : (x : M) → TangentSpace I x) : Set (ℝ × M) :=
  Prod.swap ⁻¹' maximalIntegralCurveFlowDomain v

/-- Membership in the maximal-flow domain is membership in the maximal interval through the
initial point. -/
@[simp]
theorem mem_flowDomain {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M} :
    (t, x) ∈ flowDomain v ↔ t ∈ maximalIntegralCurveInterval v x := by
  simp only [flowDomain, mem_preimage, Prod.swap_prod_mk,
    mem_maximalIntegralCurveFlowDomain]

/-! ### Trajectories, group law, and periodicity without completeness -/

section FlowLaw

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

end FlowLaw

/-! ### Local existence at time zero -/

section LocalExistence

variable [BoundarylessManifold I M] [CompleteSpace E] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

end LocalExistence

/-! ### Openness, regularity, differentials, return times, and escape -/

section CompleteModel

variable [T2Space M] [BoundarylessManifold I M] [CompleteSpace E]

section C1

variable [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}

end C1

end CompleteModel

end TauCeti
