module

import ComplexGeometry.Divisor.NormalBundle.NormalChart
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.LineBundle.Morphism.Iso
import ComplexGeometry.Algebra.AlternatingForm.CovectorChange
import ComplexGeometry.Algebra.AlternatingForm.NormalChange
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# Adjunction for holomorphic immersions of codimension one
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E X M ι κ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace NormalProjection

variable {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)

variable (e : E ≃ₗ[ℂ] F × ℂ)

variable (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

/-- Local determinant in the preferred tangent and normal frames. -/
def jacobian (x : X) : ℂ := normalDeterminant e (modelDifferential F E i x) (P.project x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,F) ∞ X] in
include hinj in
theorem jacobian_ne_zero (x : X) : P.jacobian e x ≠ 0 :=
  normalDeterminant_ne_zero e (hinj x) (P.surjective x) (P.comp_eq_zero x)

include hinj in
theorem jacobian_coeff {a x : X} (ha : x ∈ (chartAt F a).source)
    (hm : i x ∈ (chartAt E (i a)).source) (hl : x ∈ L.domain (L.indexAt a)) :
    ((((canonicalLine E M).pullback hi).tensor L).homLine (canonicalLine F X)).coeff
      (P.jacobian e) ((i a,L.indexAt a),a) x =
      normalDeterminant e (chartDifferential F E i a x) (normalChart L i P.project a x) := by
  have hv : Surjective ((P.project x).comp (preferredToChart hm).symm.toLinearMap) := by
    intro z
    obtain ⟨y,hy⟩ := P.surjective x z
    exact ⟨preferredToChart hm y,by simp [hy]⟩
  rw [LineCocycle.homLine_coeff,P.chart_eq hm,
    normalDeterminant_smul e (injective_chartDifferential hinj ha hm) hv (P.chart_comp ha hm)
      (L.factor_ne_zero (L.mem_domain x) hl),
    chartDifferential_eq ha hm,
    normalDeterminant_change_fiber e (hinj x) (P.surjective x) (P.comp_eq_zero x)
      (preferredToChart ha).symm (preferredToChart hm),det_preferredToChart hm]
  have ht := transition_comp hm (mem_chart_source E (i x)) hm
  rw [transition_self hm] at ht
  have hinv := inv_eq_of_mul_eq_one_right ht.symm
  change transition F x a x * P.jacobian e x /
    (transition E (i x) (i a) (i x) * L.factor (L.indexAt x) (L.indexAt a) x) =
    transition E (i a) (i x) (i x) * P.jacobian e x * transition F x a x /
      L.factor (L.indexAt x) (L.indexAt a) x
  rw [← hinv,div_eq_mul_inv,mul_inv,div_eq_mul_inv]
  ring

/-- Contract the ambient canonical line with a lift of the normal vector. -/
def adjunction (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x)) :
    (((canonicalLine E M).pullback hi).tensor L).Iso (canonicalLine F X) where
  hom := ⟨P.jacobian e,by
    apply ((((canonicalLine E M).pullback hi).tensor L).homLine
      (canonicalLine F X)).mem_sections_iff_at_index.mpr
    intro a
    apply (P.regular_determinant e hi hinj a).congr_of_eventuallyEq
    filter_upwards [eventually_chart (L := L) hi a] with x h
    exact P.jacobian_coeff e hi hinj h.1 h.2.1 h.2.2⟩
  ne_zero := P.jacobian_ne_zero e hinj

@[simp]
theorem adjunction_apply (x : X) :
    (P.adjunction e hi hinj).hom.val x = P.jacobian e x := rfl

end NormalProjection

end ComplexGeometry
