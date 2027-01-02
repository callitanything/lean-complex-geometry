module

import ComplexGeometry.Curve.Trace.PowerChartSum
public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace
public import ComplexGeometry.Fibration.Tube.Section.TubeGerm
public import ComplexGeometry.Curve.Trace.LocalFormCoefficient
import ComplexGeometry.Analysis.PowerResidue.PowerResidueIntegral
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Trace at a branch value for differentials on an open tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (hc : IsClosedMap q) (hf : ∀ t, (q ⁻¹' {t}).Finite)
  {U : Opens B} (hb : b ∈ U)
  (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U))
  (f : D → ℂ) (he : ∀ y : fiberTube hq.continuous U, f y.val = η.val y)

include hb he in
omit [T2Space D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem contMDiffAt_form_extension {x : D} (hx : q x = b) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((canonicalLine ℂ D).coeff f x) x := by
  have hy : x ∈ fiberTube hq.continuous U := show q x ∈ U from hx.symm ▸ hb
  apply ((canonicalLine ℂ D).contMDiffAt_openCoeff η hy (mem_chart_source ℂ x)).congr_of_eventuallyEq
  filter_upwards [(fiberTube hq.continuous U).isOpen.mem_nhds hy] with z hz
  exact (congrArg (fun w ↦ transition ℂ z x z * w) (he ⟨z,hz⟩)).trans
    ((canonicalLine ℂ D).openCoeff_apply η x ⟨z,hz⟩).symm

variable [Fintype ↥(q ⁻¹' {b})] (A : FiberPowerCharts q b)

include hb he

theorem differentialTraceOn_coeff :
    (canonicalLine ℂ B).openCoeff (differentialTraceOn hq hc hf U η) b =ᶠ[𝓝 b]
      fun t ↦ ∑ i : ↥(q ⁻¹' {b}),
        powerResidue (localMultiplicity q i.val) (formChartCoeff f (A.chart i)) (curveParameter b t) := by
  let _ := nhdsNE_neBot_curve b
  let H := fun z : ℂ ↦ ∑ i : ↥(q ⁻¹' {b}),
    powerResidue (localMultiplicity q i.val) (formChartCoeff f (A.chart i)) z
  have ha : AnalyticAt ℂ H (curveParameter b b) := by
    rw [curveParameter_self]
    apply Finset.analyticAt_fun_sum
    intro i _
    apply analyticAt_powerResidue (A.pos i)
    rw [← A.center i]
    exact analyticAt_formChartCoeff (A.compatible i) (A.mem i)
      (contMDiffAt_form_extension hq hb η f he i.property)
  have hr : ContinuousAt (H ∘ curveParameter b) b :=
    ha.continuousAt.comp (contMDiffAt_curveParameter b).continuousAt
  have hl := (canonicalLine ℂ B).contMDiffAt_openCoeff (differentialTraceOn hq hc hf U η)
    hb (mem_chart_source ℂ b)
  apply (hl.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hr).mp
  filter_upwards [(A.eventually_covers hc).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hb), self_mem_nhdsWithin] with t ht hu hn
  have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun x ↦ (hf t).mem_toFinset
  rw [(canonicalLine ℂ B).openCoeff_apply _ _ (⟨t,hu⟩ : U),
    differentialTraceOn_apply hq hc hf U η ⟨t,hu⟩ (ht.regular hq hn) _ hT f he]
  exact (ht.sum_formChartCoeff hq f hn _ hT).symm

theorem differentialTraceOn_center :
    (differentialTraceOn hq hc hf U η).val ⟨b,hb⟩ =
      ∑ i : ↥(q ⁻¹' {b}), powerResidue (localMultiplicity q i.val) (formChartCoeff f (A.chart i)) 0 := by
  have h := (differentialTraceOn_coeff hq hc hf hb η f he A).eq_of_nhds
  rw [(canonicalLine ℂ B).openCoeff_apply _ _ (⟨b,hb⟩ : U), curveParameter_self] at h
  simpa only [canonicalLine, id_eq, transition_self (mem_chart_source ℂ b), one_mul] using h

end ComplexGeometry
