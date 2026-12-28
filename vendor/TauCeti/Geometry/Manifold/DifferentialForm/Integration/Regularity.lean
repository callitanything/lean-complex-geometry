/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Integration/Regularity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ExtChartAt.Integral
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Convex.Measure

/-!
# Integrability of compactly supported continuous top forms

A finite open chart cover with compact coordinate bounds controls each local coefficient.
Unsigned Jacobian transport then gives integrability on every preferred chart, using only
the model's Borel measurable structure. No Hausdorff or orientation assumption on the
manifold is needed; a model basis records the actual top degree.

The resulting chart formula characterizes the oriented integral of such forms; on a
finite-dimensional normed space with a constant orientation it is the Haar integral of the
coefficient in a positively oriented basis. On `ℝ` with its standard orientation
`TauCeti.Manifold.Orientation.real` it is the Lebesgue integral of the value on `1`
(`TauCeti.integralTopForm_real_eq_integral`). On compactly supported forms the integral is
additive and respects subtraction, and on a compact manifold integration of smooth top forms is a
linear functional (`TauCeti.SmoothForm.integralTopFormₗ`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ} {n : WithTop ℕ∞} {φ : RoughForm I M ℝ k}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A compactly supported C0 top form satisfies the canonical integrability predicate.
The explicit basis records the degree; the model's Borel structure is used only internally. -/
theorem IsSmoothForm.integrableTopForm (hφ : IsSmoothForm I n φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ))
    (b : Module.Basis (Fin k) ℝ E) : IntegrableTopForm φ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨c, hc'⟩ := exists_chartCover_integrableOn (I := I) hc (ν := b.addHaar)
    fun α ↦ φ.continuousOn_signedInChartAt b α (fun _ ↦ 1) continuous_const
      (hφ.continuousOn_inChartAt α)
  exact φ.integrableTopForm_of_open_cover hc b c.center c.domain c.isOpen_domain
    (fun i ↦ by simpa only [extChartAt_source] using c.domain_subset i) c.covers hc'

end TauCeti
