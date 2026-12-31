module

public import ComplexGeometry.Curve.Trace.FiberTraceCoefficient

/-!
# Holomorphic extension of the differential trace at every value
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

include hq hc hf in
theorem eventually_regular_of_finite_curve_map (b : B) :
    ∀ᶠ t in 𝓝[≠] b, ∀ x, q x = t → modelDifferential ℂ ℂ q x 1 ≠ 0 := by
  let := (hf b).fintype
  have ha := (fiberPowerCharts hq (hf b)).eventually_covers hc
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hn
  exact ht.regular hq hn

namespace DifferentialTrace

variable (η : (canonicalLine ℂ D).sections)

/-- Use centered power charts at each individual value. -/
def value (t : B) : ℂ :=
  letI := (hf t).fintype
  (fiberPowerCharts hq (hf t)).traceCoefficient η t

include hc in
theorem value_of_regular (ht : ∀ x, q x = b → modelDifferential ℂ ℂ q x 1 ≠ 0)
    (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = b) :
    value hq hf η b = ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1 := by
  let := (hf b).fintype
  let A := fiberPowerCharts hq (hf b)
  have h := (A.eventually_covers hc).self_of_nhds
  have he := h.traceCoefficient_eq η hq ht T hT
  rw [transition_self (mem_chart_source ℂ b), one_mul] at he
  exact he

include hc in
theorem value_coeff (b : B) :
    letI := (hf b).fintype
    (canonicalLine ℂ B).coeff (value hq hf η) b =ᶠ[𝓝 b]
      (fiberPowerCharts hq (hf b)).traceCoefficient η := by
  let := (hf b).fintype
  let A := fiberPowerCharts hq (hf b)
  filter_upwards [A.eventually_covers hc] with t ht
  change transition ℂ t b t * value hq hf η t = A.traceCoefficient η t
  by_cases he : t = b
  · subst t
    rw [transition_self (mem_chart_source ℂ b), one_mul]
    rfl
  have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun x ↦ (hf t).mem_toFinset
  have hd := ht.regular hq he
  rw [value_of_regular hq hc hf η hd _ hT, ht.traceCoefficient_eq η hq hd _ hT]

include hc in
theorem mem_sections : value hq hf η ∈ (canonicalLine ℂ B).sections := by
  apply (canonicalLine ℂ B).mem_sections_iff_at_index.mpr
  intro t
  let := (hf t).fintype
  exact ((fiberPowerCharts hq (hf t)).contMDiffAt_traceCoefficient η).congr_of_eventuallyEq
    (value_coeff hq hc hf η t)

end DifferentialTrace

end ComplexGeometry
