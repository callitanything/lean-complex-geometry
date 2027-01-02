module

import ComplexGeometry.Algebra.AlternatingForm.CovectorChange
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
import ComplexGeometry.Manifold.Derivative.NormalDeterminant
public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# The normal projection and the Jacobian in local coordinates
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E X M ι κ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

namespace NormalProjection

variable {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)

theorem chart_eq {a x : X} (hm : i x ∈ (chartAt E (i a)).source) :
    normalChart L i P.project a x =
      L.factor (L.indexAt x) (L.indexAt a) x •
        (P.project x).comp (preferredToChart hm).symm.toLinearMap := rfl

theorem chart_surjective {a x : X} (hm : i x ∈ (chartAt E (i a)).source)
    (hl : x ∈ L.domain (L.indexAt a)) : Surjective (normalChart L i P.project a x) := by
  rw [P.chart_eq hm]
  apply surjective_smul_covector _ (L.factor_ne_zero (L.mem_domain x) hl)
  intro z
  obtain ⟨y,hy⟩ := P.surjective x z
  exact ⟨preferredToChart hm y,by simp [hy]⟩

variable [IsManifold 𝓘(ℂ,F) ∞ X]

theorem chart_comp {a x : X} (ha : x ∈ (chartAt F a).source)
    (hm : i x ∈ (chartAt E (i a)).source) :
    ((P.project x).comp (preferredToChart hm).symm.toLinearMap).comp
      (chartDifferential F E i a x) = 0 := by
  rw [chartDifferential_eq ha hm]
  apply LinearMap.ext
  intro v
  simpa using DFunLike.congr_fun (P.comp_eq_zero x) ((preferredToChart ha).symm v)

theorem normalChart_comp {a x : X} (ha : x ∈ (chartAt F a).source)
    (hm : i x ∈ (chartAt E (i a)).source) :
    (normalChart L i P.project a x).comp (chartDifferential F E i a x) = 0 := by
  rw [P.chart_eq hm,LinearMap.smul_comp,P.chart_comp ha hm,smul_zero]

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] (e : E ≃ₗ[ℂ] F × ℂ)

variable (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ X]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] in
include hi in
theorem eventually_chart (a : X) :
    ∀ᶠ x in 𝓝 a, x ∈ (chartAt F a).source ∧ i x ∈ (chartAt E (i a)).source ∧
      x ∈ L.domain (L.indexAt a) := by
  filter_upwards [(chartAt F a).open_source.mem_nhds (mem_chart_source F a),
    hi.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E (i a)).open_source.mem_nhds (mem_chart_source E (i a))),
    (L.domain _).isOpen.mem_nhds (L.mem_domain a)] with x hx hm hl
  exact ⟨hx,hm,hl⟩

include hi hinj in
theorem regular_determinant (a : X) :
    ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ (fun x ↦ normalDeterminant e
      (chartDifferential F E i a x) (normalChart L i P.project a x)) a := by
  apply contMDiffAt_normalDeterminant e (contMDiffAt_chartDifferential hi.contMDiffAt)
    (P.regular a)
  filter_upwards [eventually_chart (L := L) hi a] with x h
  exact ⟨injective_chartDifferential hinj h.1 h.2.1,
    P.chart_surjective h.2.1 h.2.2,P.normalChart_comp h.1 h.2.1⟩

end NormalProjection

end ComplexGeometry
