module

public import ComplexGeometry.Curve.Trace.FiniteTraceSection
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Sheaf.Module
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Trace of holomorphic differentials for a finite closed map of curves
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
theorem dense_regular_of_finite_curve_map :
    Dense {t : B | ∀ x, q x = t → modelDifferential ℂ ℂ q x 1 ≠ 0} := by
  apply dense_of_mem_codiscrete_curve
  exact mem_codiscrete_iff_forall_mem_nhdsNE.mpr (eventually_regular_of_finite_curve_map hq hc hf)

open DifferentialTrace in
/-- The trace is characterized on regular fibers by summing the
coefficient divided by the differential. Its holomorphic extension
also covers ramified and empty fibers. -/
def differentialTrace :
    (canonicalLine ℂ D).sections →ₗ[ℂ] (canonicalLine ℂ B).sections where
  toFun η := ⟨_, mem_sections hq hc hf η⟩
  map_add' η ξ := by
    apply LineCocycle.eq_of_dense (dense_regular_of_finite_curve_map hq hc hf)
    intro t ht
    have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun _ ↦ (hf t).mem_toFinset
    change value hq hf (η + ξ) t = value hq hf η t + value hq hf ξ t
    rw [value_of_regular hq hc hf _ ht _ hT, value_of_regular hq hc hf η ht _ hT,
      value_of_regular hq hc hf ξ ht _ hT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_div _ _ _
  map_smul' c η := by
    apply LineCocycle.eq_of_dense (dense_regular_of_finite_curve_map hq hc hf)
    intro t ht
    have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun _ ↦ (hf t).mem_toFinset
    change value hq hf (c • η) t = c * value hq hf η t
    rw [value_of_regular hq hc hf _ ht _ hT, value_of_regular hq hc hf η ht _ hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _

theorem differentialTrace_apply (η : (canonicalLine ℂ D).sections)
    (ht : ∀ x, q x = b → modelDifferential ℂ ℂ q x 1 ≠ 0)
    (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = b) :
    (differentialTrace hq hc hf η).val b =
      ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1 :=
  DifferentialTrace.value_of_regular hq hc hf η ht T hT

theorem differentialTrace_unique (η : (canonicalLine ℂ D).sections)
    (ξ : (canonicalLine ℂ B).sections)
    (he : ∀ t, (∀ x, q x = t → modelDifferential ℂ ℂ q x 1 ≠ 0) →
      ∀ T : Finset D, (∀ x, x ∈ T ↔ q x = t) →
      ξ.val t = ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1) :
    ξ = differentialTrace hq hc hf η := by
  apply LineCocycle.eq_of_dense (dense_regular_of_finite_curve_map hq hc hf)
  intro t ht
  have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun _ ↦ (hf t).mem_toFinset
  exact (he t ht _ hT).trans (differentialTrace_apply hq hc hf η ht _ hT).symm

theorem differentialTrace_smul (a : HolomorphicFunction ℂ B) (η : (canonicalLine ℂ D).sections) :
    differentialTrace hq hc hf (holomorphicPullback hq a • η) = a • differentialTrace hq hc hf η := by
  apply LineCocycle.eq_of_dense (dense_regular_of_finite_curve_map hq hc hf)
  intro t ht
  have hT : ∀ x, x ∈ (hf t).toFinset ↔ q x = t := fun _ ↦ (hf t).mem_toFinset
  rw [LineCocycle.sections_smul_apply, differentialTrace_apply hq hc hf _ ht _ hT,
    differentialTrace_apply hq hc hf η ht _ hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change a (q x) * η.val x / _ = _
  rw [(hT x).mp hx, mul_div_assoc]

end ComplexGeometry
