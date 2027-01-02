module

import ComplexGeometry.Curve.Map.FiberRootSums
public import ComplexGeometry.Fibration.Parameter.FiberPowerDerivative
import ComplexGeometry.Analysis.PowerResidue.PowerResidueRegular
public import ComplexGeometry.Analysis.PowerResidue.Basic
public import ComplexGeometry.Curve.Map.FiberRootCover
import ComplexGeometry.Analysis.PowerResidue.PowerResidueIntegral

/-!
# A local coefficient for the trace of a holomorphic differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace FiberPowerCharts

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}
variable (A : FiberPowerCharts q b)

variable [Fintype ↥(q ⁻¹' {b})] (η : (canonicalLine ℂ D).sections)

open Polynomial

/-- The local trace in the preferred base frame at `b`. -/
def traceCoefficient (t : B) : ℂ :=
  ∑ i : ↥(q ⁻¹' {b}), powerResidue (localMultiplicity q i.val) (A.coefficient η i)
    (curveParameter b t)

theorem contMDiffAt_traceCoefficient : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (A.traceCoefficient η) b := by
  let F := fun z : ℂ ↦ ∑ i : ↥(q ⁻¹' {b}),
    powerResidue (localMultiplicity q i.val) (A.coefficient η i) z
  have ha : AnalyticAt ℂ F (curveParameter b b) := by
    rw [curveParameter_self]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦
      analyticAt_powerResidue (A.pos i) (A.analyticAt_coefficient η i)
  exact ha.contDiffAt.contMDiffAt.comp b (contMDiffAt_curveParameter b)

variable {A} {t : B}

omit [Fintype ↥(q ⁻¹' {b})] in
theorem Covers.regular (h : A.Covers t) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hne : t ≠ b)
    (x : D) (hx : q x = t) : modelDifferential ℂ ℂ q x 1 ≠ 0 := by
  obtain ⟨i,hi⟩ := h.cover x hx
  exact A.regular_of_ne hq hi (hx ▸ hne)

theorem Covers.traceCoefficient_eq (h : A.Covers t) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
    (ht : ∀ x, q x = t → modelDifferential ℂ ℂ q x 1 ≠ 0)
    (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = t) :
    A.traceCoefficient η t = transition ℂ t b t *
      ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1 := by
  rw [h.sum_roots T hT, traceCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr (z : ℂ) (hz : z ∈ nthRootsFinset (localMultiplicity q i.val) (curveParameter b t)) :=
    (mem_nthRootsFinset (A.pos i) _).mp hz
  have hn (z : ℂ) (hz : z ∈ nthRootsFinset (localMultiplicity q i.val) (curveParameter b t)) :
      (localMultiplicity q i.val : ℂ) * z ^ (localMultiplicity q i.val - 1) ≠ 0 := by
    have hm := h.roots i z (hr z hz)
    have hh := (A.derivative_ne_zero_iff hq ((A.chart i).map_target hm)).mp
      (ht _ (h.map_root i (hr z hz)))
    rwa [(A.chart i).right_inv hm] at hh
  rw [powerResidue_eq_sum_of_regular (A.pos i) _ hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm := h.roots i z (hr z hz)
  have hh := A.trace_summand hq ((A.chart i).map_target hm) η
  rw [h.map_root i (hr z hz), (A.chart i).right_inv hm] at hh
  exact hh.symm

end FiberPowerCharts

end ComplexGeometry
