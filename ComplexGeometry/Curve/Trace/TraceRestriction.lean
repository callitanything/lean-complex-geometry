module

public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Restriction of the differential trace to smaller opens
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

theorem differentialTraceOn_restrict {U V : Opens B} (h : U ≤ V)
    (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous V)) :
    differentialTraceOn hq hc hf U ((canonicalLine ℂ D).restrictSections
      (show fiberTube hq.continuous U ≤ fiberTube hq.continuous V from fun _ hy ↦ h hy) η) =
    (canonicalLine ℂ B).restrictSections h (differentialTraceOn hq hc hf V η) := by
  apply LineCocycle.eq_of_dense (L := (canonicalLine ℂ B).restrict U)
    ((dense_regular_of_finite_curve_map hq hc hf).preimage U.isOpen.isOpenMap_subtypeVal)
  intro t ht
  let f := Function.extend (Subtype.val : fiberTube hq.continuous V → D) η.val 0
  have he (y : fiberTube hq.continuous V) : f y.val = η.val y :=
    Subtype.val_injective.extend_apply _ _ y
  have hT : ∀ x, x ∈ (hf t.val).toFinset ↔ q x = t.val := fun _ ↦ (hf t.val).mem_toFinset
  rw [LineCocycle.restrictSections_apply, differentialTraceOn_apply hq hc hf U _ t ht _ hT f
    (fun y ↦ he ⟨y.val,h y.property⟩),
    differentialTraceOn_apply hq hc hf V η (Opens.inclusion h t) ht _ hT f he]

theorem differentialTraceOn_toOpen (U : Opens B) (η : (canonicalLine ℂ D).sections) :
    differentialTraceOn hq hc hf U ((canonicalLine ℂ D).toOpen (fiberTube hq.continuous U) η) =
      (canonicalLine ℂ B).toOpen U (differentialTrace hq hc hf η) := by
  apply LineCocycle.eq_of_dense (L := (canonicalLine ℂ B).restrict U)
    ((dense_regular_of_finite_curve_map hq hc hf).preimage U.isOpen.isOpenMap_subtypeVal)
  intro t ht
  have hT : ∀ x, x ∈ (hf t.val).toFinset ↔ q x = t.val := fun _ ↦ (hf t.val).mem_toFinset
  rw [LineCocycle.toOpen_apply,
    differentialTraceOn_apply hq hc hf U _ t ht _ hT η.val (fun y ↦ rfl),
    differentialTrace_apply hq hc hf η ht _ hT]

end ComplexGeometry
