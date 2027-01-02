module

import ComplexGeometry.Fibration.Residue.Pairing.TracePairingValue
import ComplexGeometry.Curve.Trace.PrescribedTraceGerms
import ComplexGeometry.Analysis.PowerResidue.PowerResidueUnit
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace

/-!
# When a line multiplier gives a unit under the trace
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

namespace LineCocycle

variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (hc : IsClosedMap q) (hf : ∀ t, (q ⁻¹' {t}).Finite)
  {ι : Type*} {L : LineCocycle ℂ D ι} (a : L.Hom (canonicalLine ℂ D))

/-- The trace detects the local ring of the entire finite fiber,
including at a ramification point. -/
theorem exists_differentialTraceOn_eq_one {x : D} (hx : q x = b)
    (hlt : (L.homLine (canonicalLine ℂ D)).vanishingOrder a x < localMultiplicity q x) :
    ∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 1 := by
  classical
  let i : ↥(q ⁻¹' {b}) := ⟨x,hx⟩
  let _ := (hf b).fintype
  let A := fiberPowerCharts hq (hf b)
  have ha := a.analyticAt_chartFactor (A.compatible i) (A.mem i)
  have ho := a.analyticOrderAt_chartFactor (A.compatible i) (A.mem i)
  rw [A.center i] at ha ho
  obtain ⟨G,hG,hg⟩ := exists_powerResidue_eq_one ha (ho.trans_lt hlt)
  let g : ↥(q ⁻¹' {b}) → ℂ → ℂ := fun k ↦ if k = i then G else 0
  have hg' (k) : AnalyticAt ℂ (g k) 0 := by
    by_cases h : k = i
    · simpa only [g,ite_eq_left h] using hG
    · simp only [g,ite_eq_right h]
      exact analyticAt_const
  obtain ⟨U,hb,v,hv⟩ := exists_openCoeff_powerChart hq hc hf A L g hg'
  refine ⟨U,hb,v,?_⟩
  rw [differentialTraceOn_mapOn hq hc hf a A hb v g hv, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _)]
  · simpa only [g, ite_eq_left rfl] using hg.eq_of_nhds
  · intro k _ hk
    simp [g,hk,powerResidue_zero]

theorem differentialTraceOn_eq_zero_of_le
    (h : ∀ x, q x = b → localMultiplicity q x ≤ (L.homLine (canonicalLine ℂ D)).vanishingOrder a x)
    {U : Opens B} (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)) :
    (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 0 := by
  let _ := (hf b).fintype
  let A := fiberPowerCharts hq (hf b)
  let g := fun i : ↥(q ⁻¹' {b}) ↦ L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm
  rw [differentialTraceOn_mapOn hq hc hf a A hb v g (fun i ↦ EventuallyEq.rfl)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have ha := a.analyticAt_chartFactor (A.compatible i) (A.mem i)
  have ho := a.analyticOrderAt_chartFactor (A.compatible i) (A.mem i)
  rw [A.center i] at ha ho
  exact powerResidue_mul_zero_of_le (A.pos i) ha (analyticAt_openCoeff_powerChart hq A hb v i)
    ((h _ i.property).trans_eq ho.symm)

theorem exists_differentialTraceOn_ne_zero_iff :
    (∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ ≠ 0) ↔
      ∃ x, q x = b ∧ (L.homLine (canonicalLine ℂ D)).vanishingOrder a x < localMultiplicity q x := by
  constructor
  · rintro ⟨U,hb,v,hv⟩
    by_contra! h
    exact hv (differentialTraceOn_eq_zero_of_le hq hc hf a h hb v)
  · rintro ⟨x,hx,hlt⟩
    obtain ⟨U,hb,v,hv⟩ := exists_differentialTraceOn_eq_one hq hc hf a hx hlt
    exact ⟨U,hb,v,hv.trans_ne one_ne_zero⟩

end LineCocycle

end ComplexGeometry
