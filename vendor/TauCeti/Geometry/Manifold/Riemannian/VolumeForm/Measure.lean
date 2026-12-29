/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/VolumeForm/Measure.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.Density.TopForm
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Integrating against the Riemannian volume form

On an oriented manifold `M` with a continuous Riemannian metric there are two ways to integrate a
function `f`: as the top form `f dV` against the orientation (`TauCeti.integralTopForm`), where
`dV` is the Riemannian volume form `TauCeti.riemannianVolumeForm`, and against the Riemannian
volume measure `TauCeti.riemannianVolume`, which uses no orientation. This file proves that they
agree on continuous compactly supported functions:

`∫_M f dV = ∫ f d(vol_g)`.

Integral identities proved for forms, such as Stokes' theorem or the pairing of closed forms with
de Rham classes, thereby become statements about integrals against the Riemannian measure. The
Riemannian measure is also the measure `|dV|` of the volume form
(`TauCeti.measure_riemannianVolumeForm`).

The identity is the oriented case of the orientation-free identity `∫ f d(vol_g) = ∫ f ρ_g` for
the Riemannian density `ρ_g` (`TauCeti.integral_riemannianVolume_eq_integralDensity`): the integral
of a top form is the integral of its density (`TauCeti.integralTopForm_eq_integralDensity`), and the
density of `f dV` is `f ρ_g` (`TauCeti.toDensity_riemannianVolumeForm`). In the chart at `α`, with
model basis `b` the standard basis `Module.finBasis` reindexed, the coefficient `dV(∂₁, …, ∂ₙ)` of
the volume form is `±√(det g)`, the chart volume density `TauCeti.chartVolumeDensity` up to sign
(`TauCeti.abs_inChartAt_riemannianVolumeForm`); with the chart sign of the orientation the signs
cancel (`TauCeti.signBasis_mul_signedInChartAt_smul_riemannianVolumeForm`). This holds in every
dimension, including dimension `0`.

## Main results

* `TauCeti.abs_inChartAt_riemannianVolumeForm` and
  `TauCeti.signBasis_mul_signedInChartAt_smul_riemannianVolumeForm`: in a chart, the coefficient of
  the volume form is the chart volume density up to sign, and the signed coefficient of `f dV`
  against the model-basis sign is `√(det g) f`.
* `TauCeti.measure_riemannianVolumeForm`: the measure `|dV|` of the volume form is the Riemannian
  volume measure.
* `TauCeti.integralTopForm_smul_riemannianVolumeForm`: `∫_M f dV = ∫ f d(vol_g)` for continuous
  compactly supported `f`.
* `TauCeti.integralTopForm_riemannianVolumeForm`: on a compact manifold, `∫_M dV` is the total
  Riemannian volume.
* `TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm`: the energy
  `∫_M |φ|² dV` of a compactly supported smooth form is its energy against the Riemannian
  measure.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Proposition 2.44 and the Riemannian density following it.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (integration of top forms and densities, and the Riemannian density).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {m : ℕ}

section Integral

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- **Integration against the Riemannian volume form is integration against the Riemannian
measure.** On an oriented manifold of any dimension with a continuous Riemannian metric, the
integral of the top form `f dV`, for the Riemannian volume form `dV` of the orientation and a
continuous compactly supported function `f`, is the integral of `f` against the Riemannian volume
measure: `∫_M f dV = ∫ f d(vol_g)`. -/
theorem integralTopForm_smul_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin m)) {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) =
      ∫ x, f x ∂riemannianVolume I M := by
  obtain ⟨l, -⟩ := o.exists_lift
  have : Fact (finrank ℝ E = m) := ⟨by simpa using l.card_eq.symm⟩
  rw [integralTopForm_eq_integralDensity, RoughForm.toDensity_fun_smul,
    toDensity_riemannianVolumeForm,
    integral_riemannianVolume_eq_integralDensity (m := m) hf hc]

end Integral

end TauCeti
