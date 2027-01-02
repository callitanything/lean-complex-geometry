module

public import ComplexGeometry.Curve.Trace.LocalFormCoefficient
import ComplexGeometry.Curve.Trace.FiberTraceCoefficient
public import ComplexGeometry.Analysis.PowerResidue.Basic
public import ComplexGeometry.Curve.Map.FiberRootCover
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Analysis.PowerResidue.PowerResidueRegular
import ComplexGeometry.Curve.Map.FiberRootSums
import ComplexGeometry.Curve.Trace.DifferentialTraceChart

/-!
# Finite trace sums for arbitrary fields of covectors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

namespace FiberPowerCharts

variable (A : FiberPowerCharts q b) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (f : D → ℂ)

include hq

theorem formChartCoeff_div {i : ↥(q ⁻¹' {b})} {x : D} (hx : x ∈ (A.chart i).source) :
    formChartCoeff f (A.chart i) (A.chart i x) /
      ((localMultiplicity q i.val : ℂ) * A.chart i x ^ (localMultiplicity q i.val - 1)) =
    transition ℂ (q x) b (q x) * (f x / modelDifferential ℂ ℂ q x 1) := by
  have hn := TauCeti.deriv_symm_trans_ne_zero (A.compatible i) (chart_mem_maximalAtlas x)
    hx (mem_chart_source ℂ x)
  have ht := transition_ne_zero (mem_chart_source ℂ (q x)) (A.base i x hx)
  rw [formChartCoeff_apply (A.compatible i) hx,
    ← mul_div_mul_right (f x) (modelDifferential ℂ ℂ q x 1) hn,
    curve_derivative_change (hq x) (A.compatible i) hx (A.base i x hx) (A.hasDerivAt_chart hx),
    ← mul_div_assoc, mul_div_mul_left _ _ ht]

open Polynomial

variable [Fintype ↥(q ⁻¹' {b})] {A} {t : B}

/-- This identity lives on regular fibers. Only the subsequent extension
over the center needs holomorphicity of the coefficients. -/
theorem Covers.sum_formChartCoeff (h : A.Covers t) (hne : t ≠ b)
    (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = t) :
    ∑ i : ↥(q ⁻¹' {b}),
        powerResidue (localMultiplicity q i.val) (formChartCoeff f (A.chart i)) (curveParameter b t) =
      transition ℂ t b t * ∑ x ∈ T, f x / modelDifferential ℂ ℂ q x 1 := by
  rw [h.sum_roots T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr (z : ℂ) (hz : z ∈ nthRootsFinset (localMultiplicity q i.val) (curveParameter b t)) :=
    (mem_nthRootsFinset (A.pos i) _).mp hz
  have hn (z : ℂ) (hz : z ∈ nthRootsFinset (localMultiplicity q i.val) (curveParameter b t)) :
      (localMultiplicity q i.val : ℂ) * z ^ (localMultiplicity q i.val - 1) ≠ 0 := by
    have hm := h.roots i z (hr z hz)
    have hh := (A.derivative_ne_zero_iff hq ((A.chart i).map_target hm)).mp
      (h.regular hq hne _ (h.map_root i (hr z hz)))
    rwa [(A.chart i).right_inv hm] at hh
  rw [powerResidue_eq_sum_of_regular (A.pos i) _ hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm := h.roots i z (hr z hz)
  have hh := A.formChartCoeff_div hq f ((A.chart i).map_target hm)
  rw [h.map_root i (hr z hz), (A.chart i).right_inv hm] at hh
  exact hh

end FiberPowerCharts

end ComplexGeometry
