module

public import ComplexGeometry.Curve.Trace.DifferentialTrace
import ComplexGeometry.Analysis.PowerResidue.PowerResidueLinear
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Independence of power charts and the trace on a ramified fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}
variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite)
variable [Fintype ↥(q ⁻¹' {b})] (A : FiberPowerCharts q b)
  (η : (canonicalLine ℂ D).sections)

/-- Any family of disjoint power charts computes the germ of the same
differential. -/
theorem differentialTrace_coeff :
    (canonicalLine ℂ B).coeff (differentialTrace hq hc hf η).val b =ᶠ[𝓝 b]
      A.traceCoefficient η := by
  let _ := nhdsNE_neBot_curve b
  have hleft := (canonicalLine ℂ B).mem_sections_iff_at_index.mp
    (differentialTrace hq hc hf η).property b
  apply (hleft.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (A.contMDiffAt_traceCoefficient η).continuousAt).mp
  filter_upwards [(A.eventually_covers hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht hn
  have hd := ht.regular hq hn
  have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun _ ↦ (hf t).mem_toFinset
  change transition ℂ t b t * (differentialTrace hq hc hf η).val t = A.traceCoefficient η t
  rw [differentialTrace_apply hq hc hf η hd _ hT, ht.traceCoefficient_eq η hq hd _ hT]

open TauCeti.RiemannSurface in
theorem differentialTrace_center :
    (differentialTrace hq hc hf η).val b =
      ∑ i : ↥(q ⁻¹' {b}), powerResidue (localMultiplicity q i.val) (A.coefficient η i) 0 := by
  have he := (differentialTrace_coeff hq hc hf A η).eq_of_nhds
  change transition ℂ b b b * _ = _ at he
  simpa only [transition_self (mem_chart_source ℂ b), one_mul,
    FiberPowerCharts.traceCoefficient, curveParameter_self] using he

open TauCeti.RiemannSurface in
theorem differentialTrace_center_single (i : ↥(q ⁻¹' {b}))
    (hz : ∀ k, k ≠ i → A.coefficient η k =ᶠ[𝓝 (0 : ℂ)] 0) :
    (differentialTrace hq hc hf η).val b =
      powerResidue (localMultiplicity q i.val) (A.coefficient η i) 0 := by
  rw [differentialTrace_center hq hc hf A η, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro k _ hk
  rw [(powerResidue_congr (A.pos k) (hz k hk)).eq_of_nhds, powerResidue_zero]
  simp

end ComplexGeometry
