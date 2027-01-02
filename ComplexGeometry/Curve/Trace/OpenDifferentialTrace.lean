module

public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
public import ComplexGeometry.Topology.Map.Finite.FiniteTube
public import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Curve.Trace.DifferentialTrace
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Curve.Trace.DifferentialTraceGerm

/-!
# Trace on the preimage of an arbitrary open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B}
variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite)
variable (U : Opens B)

def differentialTraceOn :
    (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U) →ₗ[ℂ]
      (canonicalLine ℂ B).sectionsOn U :=
  (canonicalOpenEquiv ℂ U).symm.toLinearMap.comp
    ((differentialTrace (contMDiff_tubeProjection hq U)
      (isClosedMap_tubeProjection_of_finite hq.continuous hc hf U)
      (finite_fiber_tubeProjection hq.continuous hf U)).comp
      (canonicalOpenEquiv ℂ (fiberTube hq.continuous U)).toLinearMap)

theorem differentialTraceOn_smul (a : HolomorphicFunction ℂ U)
    (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U)) :
    differentialTraceOn hq hc hf U (holomorphicPullback (contMDiff_tubeProjection hq U) a • η) =
      a • differentialTraceOn hq hc hf U η := by
  apply (canonicalOpenEquiv ℂ U).injective
  exact differentialTrace_smul (contMDiff_tubeProjection hq U)
    (isClosedMap_tubeProjection_of_finite hq.continuous hc hf U)
    (finite_fiber_tubeProjection hq.continuous hf U) a (canonicalOpenEquiv ℂ _ η)

/-- The coefficient may be represented by any function agreeing with
the given section on the open tube. -/
theorem differentialTraceOn_apply
    (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U)) (t : U)
    (ht : ∀ x, q x = t.val → modelDifferential ℂ ℂ q x 1 ≠ 0)
    (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = t.val)
    (f : D → ℂ) (he : ∀ y : fiberTube hq.continuous U, f y.val = η.val y) :
    (differentialTraceOn hq hc hf U η).val t =
      ∑ x ∈ T, f x / modelDifferential ℂ ℂ q x 1 := by
  have hfin := finite_fiber_tubeProjection hq.continuous hf U
  have hr (y : fiberTube hq.continuous U) (hy : tubeProjection hq.continuous U y = t) :
      modelDifferential ℂ ℂ (tubeProjection hq.continuous U) y 1 ≠ 0 := by
    rw [modelDifferential_tubeProjection hq]
    exact ht _ (congrArg Subtype.val hy)
  have hS : ∀ y, y ∈ (hfin t).toFinset ↔ tubeProjection hq.continuous U y = t :=
    fun _ ↦ (hfin t).mem_toFinset
  have hh := differentialTrace_apply (contMDiff_tubeProjection hq U)
    (isClosedMap_tubeProjection_of_finite hq.continuous hc hf U) hfin
    (canonicalOpenEquiv ℂ _ η) hr _ hS
  apply hh.trans
  apply sum_tubeProjection_fiber hq.continuous U t _ hS T hT
  intro y _
  rw [modelDifferential_tubeProjection hq, canonicalOpenEquiv_apply, he]

end ComplexGeometry
