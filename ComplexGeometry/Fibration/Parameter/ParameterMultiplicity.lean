module

import ComplexGeometry.Curve.Map.FiberPowerCharts
import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Curve.Chart.CurveParameter
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-!
# The finite fiber ideal in a curve coordinate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

variable [T1Space D] {x : D}

omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem curveOrderAt_parameter_comp (hq : ContinuousAt q x)
    (hf : (q ⁻¹' {b}).Finite) (hx : q x = b) :
    curveOrderAt (curveParameter b ∘ q) x = localMultiplicity q x := by
  subst b
  have : Nonempty B := ⟨q x⟩
  have hn : curveOrderAt (curveParameter (q x) ∘ q) x ≠ ⊤ := by
    intro h
    apply not_eventuallyConst_of_finite_fiber x hf
    have he : q =ᶠ[𝓝 x] fun _ ↦ q x := by
      filter_upwards [curveOrderAt_eq_top.mp h, hq.eventually
        ((chartAt ℂ (q x)).open_source.mem_nhds (mem_chart_source ℂ (q x)))] with y hy hy'
      exact (curveParameter_eq_zero_iff hy').mp hy
    exact eventuallyConst_iff_exists_eventuallyEq.mpr ⟨_,he⟩
  rw [localMultiplicity_def]
  exact (Nat.cast_analyticOrderNatAt hn).symm

namespace LineCocycle

variable {ι : Type*} (L : LineCocycle ℂ D ι) (a : L.sections)

theorem vanishingOrder_lt_localMultiplicity_iff (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q x)
    (hf : (q ⁻¹' {b}).Finite) (hx : q x = b) :
    L.vanishingOrder a x < localMultiplicity q x ↔
      ¬ ∃ g : D → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g x ∧
        ∀ᶠ y in 𝓝 x, L.coeff a.val (L.indexAt x) y = g y * curveParameter b (q y) := by
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (q x) := by
    rw [hx]
    exact contMDiffAt_curveParameter b
  rw [← curveOrderAt_parameter_comp hq.continuousAt hf hx, vanishingOrder, ← not_le,
    curveOrderAt_le_iff (ht.comp x hq) (L.mem_sections_iff_at_index.mp a.property x)]
  rfl

end LineCocycle

end ComplexGeometry
