module

public import ComplexGeometry.Algebra.AlternatingForm.NormalCovector
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Algebra.AlternatingForm.CovectorChange
import ComplexGeometry.Divisor.NormalBundle.NormalChart
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential
import ComplexGeometry.Manifold.Derivative.LinearDeterminant

/-!
# Construction of the normal quotient line

The transition factors in determinant coordinates define a candidate line.
Its holomorphic quotient map identifies it with the normal bundle of an
immersion. The adjunction theorem applies to any presentation of the quotient.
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

variable {i : X → M} (e : E ≃ₗ[ℂ] F × ℂ)

variable (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

/-- Determinant coordinates for the one-dimensional quotient. -/
def normalLine : LineCocycle F X X :=
  (((canonicalLine E M).pullback hi).homLine (canonicalLine F X)).centered

theorem normalLine_factor (a b x : X) :
    (normalLine hi).factor a b x = transition F a b x / transition E (i a) (i b) (i x) := by
  change transition E (i a) (i b) (i x) ^ (-1 : ℤ) * transition F a b x = _
  rw [zpow_neg,zpow_one,mul_comm,div_eq_mul_inv]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,F) ∞ X]
  [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem injective_modelDifferential (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
    (x : X) : Injective (modelDifferential F E i x) := hinj x

theorem normalLine_chart {a x : X} (ha : x ∈ (chartAt F a).source)
    (hm : i x ∈ (chartAt E (i a)).source) (z : E) :
    normalChart (normalLine hi) i (fun y ↦ normalCovector e (injective_modelDifferential hinj y))
      a x z =
      LinearMap.det (e.toLinearMap.comp
        ((chartDifferential F E i a x).coprod (LinearMap.toSpanSingleton ℂ E z))) := by
  have he := normalCovector_change e (injective_modelDifferential hinj x)
    (preferredToChart ha).symm (preferredToChart hm) (injective_chartDifferential hinj ha hm) z
  rw [det_preferredToChart hm] at he
  have ht := transition_comp hm (mem_chart_source E (i x)) hm
  rw [transition_self hm] at ht
  change (normalLine hi).factor x a x *
    normalCovector e (injective_modelDifferential hinj x) ((preferredToChart hm).symm z) = _
  rw [normalLine_factor,div_eq_mul_inv,inv_eq_of_mul_eq_one_right ht.symm]
  refine Eq.trans ?_ (he.symm.trans (normalCovector_apply e (injective_chartDifferential hinj ha hm) z))
  have hr : LinearMap.det (preferredToChart ha).symm.toLinearMap = transition F x a x := rfl
  rw [hr]
  ring

/-- A surjective holomorphic map with kernel the image of the differential. -/
def normalLineProjection (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x)) :
    NormalProjection E i (normalLine hi) where
  project x := normalCovector e (injective_modelDifferential hinj x)
  surjective x := normalCovector_surjective e (injective_modelDifferential hinj x)
  ker x := ker_normalCovector e (injective_modelDifferential hinj x)
  regular a z := by
    apply (contMDiffAt_det_comp_coprod e (LinearMap.toSpanSingleton ℂ E z)
      (contMDiffAt_chartDifferential hi.contMDiffAt (a := a))).congr_of_eventuallyEq
    filter_upwards [NormalProjection.eventually_chart (L := normalLine hi) hi a] with x h
    exact normalLine_chart e hi hinj h.1 h.2.1 z

theorem normalLine_picardClass :
    (normalLine hi).picardClass =
      ((canonicalLine E M).pullback hi).picardClass⁻¹ * (canonicalLine F X).picardClass := by
  unfold normalLine
  rw [(((canonicalLine E M).pullback hi).homLine (canonicalLine F X)).centeredIso.picardClass_eq,LineCocycle.homLine,
    LineCocycle.picardClass_tensor,LineCocycle.picardClass_dual]

end ComplexGeometry
