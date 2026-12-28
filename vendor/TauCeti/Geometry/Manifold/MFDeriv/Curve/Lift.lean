/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/Curve/Lift.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Velocity lifts of manifold-valued curves

A curve and its velocity determine a curve in the tangent bundle. The regularity of this lift
characterizes the next order of differentiability of the original curve.

## Main results

* `TauCeti.Manifold.curveVelocityLiftWithin` and `TauCeti.Manifold.curveVelocityLift`: the
  corresponding curves in the tangent bundle, together with their projection and fibre formulas.
  By `Filter.EventuallyEq.curveVelocityLiftWithin_eq`, the velocity lift within `s` at `t`
  depends only on the germ of the curve within `s` at `t` and on its value at `t`.
* `TauCeti.Manifold.tangentMap_curveVelocityLiftWithin`: tangent maps carry velocity lifts to
  velocity lifts, with `TauCeti.Manifold.tangentMap_curveVelocityLift` as its unrestricted form.
* `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a curve in the tangent
  bundle whose velocity projects to the curve itself is the velocity lift of its base curve, as
  along integral curves of second-order vector fields, with
  `TauCeti.Manifold.eq_curveVelocityLift_of_hasMFDerivAt` as its unrestricted form.
* `ContMDiffOn.contMDiffOn_curveVelocityLiftWithin`: the within-domain velocity lift of a
  `C^(m + 1)` curve is `C^m` on a unique-differentiability domain, and
  `ContMDiffOn.continuousOn_curveVelocityLiftWithin` is its continuous case, with open-domain and
  unrestricted forms for `curveVelocityLift`.
* `ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin` and
  `ContMDiffAt.contMDiffAt_curveVelocityLift`: regularity of the velocity lift at a parameter.
* `TauCeti.Manifold.contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin`: conversely, a
  differentiable curve whose velocity lift is `C^n` is `C^(n + 1)`, so that a curve is `C^(n + 1)`
  exactly when it is differentiable with `C^n` velocity lift. This is the bootstrapping step for
  curves solving a first-order equation on the tangent bundle, such as geodesics.
* `TauCeti.Manifold.extChartAt_tangent_curveVelocityLift`: the velocity lift of a curve has
  coordinates `(ψ ∘ c, (ψ ∘ c)')` in a tangent-bundle chart.
* `TauCeti.Manifold.curveVelocityLift_mem_extChartAt_tangent_source`: the velocity lift of a curve
  through the source of an extended chart lies in the source of the tangent-bundle chart over it.
* `TauCeti.Manifold.curveVelocityLift_eq_of_mdifferentiableAt_if_le`: two real curves meeting at
  `c`, whose concatenation at `c` is differentiable there, have the same velocity at `c`.
-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}

variable (I) in
/-- **The velocity lift** of a curve to the tangent bundle: the curve `t ↦ (γ t, γ' t)`, with the
velocity taken within the parameter set `s`. It inherits the junk values of
`TauCeti.Manifold.curveVelocityWithin` where `γ` is not differentiable within `s`. -/
def curveVelocityLiftWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)

/-- The defining formula for the velocity lift. -/
theorem curveVelocityLiftWithin_apply (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    curveVelocityLiftWithin I γ s t =
      TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t) := (rfl)

/-- The velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLiftWithin_proj (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).proj = γ t := (rfl)

/-- The fibre component of the velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLiftWithin_snd (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).snd = curveVelocityWithin I γ s t := (rfl)

variable
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {u : Set 𝕜}

/-- Applying the tangent map of a curve to the canonical unit tangent vector of its parameter
space gives its velocity lift. -/
theorem tangentMapWithin_unit_eq_curveVelocityLiftWithin {u : Set 𝕜} (t : 𝕜) :
    tangentMapWithin 𝓘(𝕜, 𝕜) I γ u
        (TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)) =
      curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_apply]
  ext <;> simp only [tangentMapWithin_proj, tangentMapWithin_snd, heq_eq_eq]
  rw [NormedSpace.fromTangentSpace_symm_apply]

section IsManifold

variable [IsManifold I 1 M]

/-- **A curve in `TM` over the velocity of its base curve is a velocity lift.** If the velocity `w`
of a curve `z` in the tangent bundle at `t`, within a parameter set `s` with unique derivatives at
`t`, projects under the derivative of the bundle projection to the point `z t` itself, then `z t`
is the velocity within `s` of the base curve `r ↦ (z r).proj` at `t`. This holds along every
integral curve of a second-order vector field on `TM`. -/
theorem eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt {z : 𝕜 → TangentBundle I M} {s : Set 𝕜}
    {t : 𝕜} {w : TangentSpace I.tangent (z t)} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hz : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I.tangent z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hvel : curveVelocityWithin I (fun r ↦ (z r).proj) s t = (z t).snd := by
    refine (curveVelocityWithin_map (f := π E (TangentSpace I))
      ((contMDiff_proj (TangentSpace I) (z t)).mdifferentiableAt (n := 1) one_ne_zero)
      hs hz.mdifferentiableWithinAt).trans ?_
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hz hs, hw]
  rw [curveVelocityLiftWithin_apply, hvel]

/-- The within-domain velocity lift of a curve that is `C^n` within a set with unique
manifold derivatives is `C^m` there when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin
    {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I n γ u t) (ht : t ∈ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u t := by
  let ι : 𝕜 → TangentBundle 𝓘(𝕜, 𝕜) 𝕜 := fun r ↦
    TotalSpace.mk' 𝕜 r ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) r).symm 1)
  have hι : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m ι t := by
    simp only [ι, NormedSpace.fromTangentSpace_symm_apply]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have hcomp := (hγ.contMDiffWithinAt_tangentMapWithin (x₀ := ι t) ht hmn hu).comp t
    hι.contMDiffWithinAt (fun _ hr ↦ hr)
  exact hcomp.congr (fun r _ ↦
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) r).symm)
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) t).symm

/-- The within-domain velocity lift of a `C^n` curve is `C^m` on a domain with unique manifold
derivatives, when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.contMDiffOn_curveVelocityLiftWithin {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I n γ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u :=
  fun t ht ↦ (hγ t ht).contMDiffWithinAt_curveVelocityLiftWithin ht hmn hu

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp) hu).continuousOn

end IsManifold

end TauCeti.Manifold

namespace TauCeti.Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N}

end TauCeti.Manifold
