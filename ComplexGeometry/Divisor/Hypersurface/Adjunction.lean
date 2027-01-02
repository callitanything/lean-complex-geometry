module

public import ComplexGeometry.LineBundle.Section.Differential.Normal
public import ComplexGeometry.Divisor.NormalBundle.NormalComparison
public import ComplexGeometry.Divisor.Hypersurface.Cartier
import ComplexGeometry.Algebra.AlternatingForm.NormalChange
import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Adjunction for the divisor line of a smooth hypersurface

For a parametrized hypersurface the differential of the canonical
section identifies the normal quotient with the restriction of its
divisor line. Adjunction then involves only the ambient line and
canonical bundles.
-/

public noncomputable section

open Function Set Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} (h : IsSmoothHypersurface F E (range i))
  (e : E ≃ₗ[ℂ] F × ℂ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

namespace IsSmoothHypersurface

omit [IsManifold 𝓘(ℂ,F) ∞ X] [TopologicalSpace X] [FiniteDimensional ℂ F] in
theorem canonicalSection_apply (x : X) : (h.canonicalSection).val (i x) = 0 :=
  (h.canonicalSection_zero_iff _).mpr (mem_range_self x)

omit [IsManifold 𝓘(ℂ,F) ∞ X] [TopologicalSpace X] [FiniteDimensional ℂ F] in
theorem canonicalSection_surjective (x : X) :
    Surjective (sectionDifferential (h.canonicalSection) (i x)) :=
  (h.isDefiningSection).transverse _ (h.canonicalSection_apply x)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ X] in
include hinj in
/-- The quotient map to the restriction of the divisor line is differentiation. -/
@[expose] def normalProjection : NormalProjection E i ((h.line).pullback hi) where
  project := sectionDifferential h.canonicalSection ∘ i
  surjective := h.canonicalSection_surjective
  ker x := by
    obtain ⟨e⟩ := h.nonempty_linearEquiv ⟨i x, mem_range_self x⟩
    let T : F →L[ℂ] E := mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x
    let : FiniteDimensional ℂ F := FiniteDimensional.of_injective T.toLinearMap (hinj x)
    exact (normalProjectionOfSection h.canonicalSection hi h.canonicalSection_apply
      e hinj h.canonicalSection_surjective).ker x
  regular := contMDiffAt_sectionDifferential_along h.canonicalSection hi h.canonicalSection_apply

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ X] in
/-- The normal projection acts by the differential of the canonical section. -/
theorem normalProjection_project (x : X) :
    (h.normalProjection hi hinj).project x = sectionDifferential h.canonicalSection (i x) := rfl

private noncomputable def chosenEquiv (x : X) : E ≃ₗ[ℂ] F × ℂ :=
  Classical.choice (h.nonempty_linearEquiv ⟨i x, mem_range_self x⟩)

/-- The normal bundle is the restriction of the divisor line. The isomorphism is chosen
from a codimension-one model identification when the source is nonempty. -/
noncomputable def normalIso : (normalLine hi).Iso ((h.line).pullback hi) := by
  classical
  by_cases hx : Nonempty X
  · let e := h.chosenEquiv (Classical.choice hx)
    exact (normalLineProjection e hi hinj).comparisonIso (h.normalProjection hi hinj)
  · let : IsEmpty X := not_nonempty_iff.mp hx
    exact ⟨0, fun x ↦ isEmptyElim x⟩

include hinj in
/-- The normal line and the restricted divisor line have the same Picard class. -/
theorem normal_picardClass :
    (normalLine hi).picardClass = ((h.line).pullback hi).picardClass :=
  (h.normalIso hi hinj).picardClass_eq

/-- Adjunction with the divisor on the ambient space. The same model identification is
used as for the normal-line isomorphism when the source is nonempty. -/
noncomputable def adjunction :
    (((canonicalLine E M).tensor (h.line)).pullback hi).Iso (canonicalLine F X) := by
  classical
  by_cases hx : Nonempty X
  · let e := h.chosenEquiv (Classical.choice hx)
    exact adjunctionOfSection (h.canonicalSection) hi (h.canonicalSection_apply)
      e hinj (h.canonicalSection_surjective)
  · let : IsEmpty X := not_nonempty_iff.mp hx
    exact ⟨0, fun x ↦ isEmptyElim x⟩


private theorem normalProduct (e : E ≃ₗ[ℂ] F × ℂ) (x : X) :
    (h.normalProjection hi hinj).jacobian e x *
      ((normalLineProjection e hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val x = 1 := by
  obtain ⟨z, hz⟩ := h.canonicalSection_surjective x 1
  have hn := (normalLineProjection e hi hinj).comparisonIso_apply (h.normalProjection hi hinj) x z
  have hj : (normalLineProjection e hi hinj).project x z =
      (h.normalProjection hi hinj).jacobian e x * sectionDifferential h.canonicalSection (i x) z := by
    change normalCovector e (injective_modelDifferential hinj x) z = _
    rw [normalCovector_apply, det_coprod_eq_normalDeterminant_apply e (injective_modelDifferential hinj x)
      (h.canonicalSection_surjective x) ((h.normalProjection hi hinj).comp_eq_zero x)]
    rfl
  change _ = sectionDifferential h.canonicalSection (i x) z at hn
  rw [hj, hz] at hn
  simpa [mul_assoc, mul_comm] using hn

omit [IsManifold 𝓘(ℂ,F) ∞ X] [FiniteDimensional ℂ F] in
private theorem jacobianChange (e e' : E ≃ₗ[ℂ] F × ℂ) (x : X) :
    (h.normalProjection hi hinj).jacobian e' x =
      LinearMap.det (e'.toLinearMap.comp e.symm.toLinearMap) *
        (h.normalProjection hi hinj).jacobian e x := by
  change normalDeterminant e' (modelDifferential F E i x) (sectionDifferential h.canonicalSection (i x)) = _
  rw [normalDeterminant_change_identification e e']
  rfl

private theorem normalChange (e e' : E ≃ₗ[ℂ] F × ℂ) (x : X) :
    ((normalLineProjection e' hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val x *
        LinearMap.det (e'.toLinearMap.comp e.symm.toLinearMap) =
      ((normalLineProjection e hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val x := by
  have h1 := h.normalProduct hi hinj e x
  have h2 := h.normalProduct hi hinj e' x
  rw [h.jacobianChange hi hinj e e' x] at h2
  apply mul_left_cancel₀ ((h.normalProjection hi hinj).jacobian_ne_zero e hinj x)
  calc
    _ = (LinearMap.det (e'.toLinearMap.comp e.symm.toLinearMap) *
      (h.normalProjection hi hinj).jacobian e x) *
        ((normalLineProjection e' hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val x := by ring
    _ = 1 := h2
    _ = _ := h1.symm

/-- The coefficients of the chosen adjunction and normal-line isomorphism are reciprocal. -/
theorem adjunction_mul_normalIso (x : X) :
    (h.adjunction hi hinj).hom.val x * (h.normalIso hi hinj).hom.val x = 1 := by
  classical
  let hx : Nonempty X := ⟨x⟩
  simp only [adjunction, normalIso, dite_eq_left hx]
  change (h.normalProjection hi hinj).jacobian
    (h.chosenEquiv (Classical.choice hx)) x * _ = 1
  exact h.normalProduct hi hinj (h.chosenEquiv (Classical.choice hx)) x

/-- The coefficients of the chosen adjunction and of the adjunction for any model
identification have the same ratio at any two points. -/
theorem adjunction_mul_eq (e : E ≃ₗ[ℂ] F × ℂ) (x y : X) :
    (h.adjunction hi hinj).hom.val x *
        ((h.normalProjection hi hinj).adjunction e hi hinj).hom.val y =
      (h.adjunction hi hinj).hom.val y *
        ((h.normalProjection hi hinj).adjunction e hi hinj).hom.val x := by
  classical
  let hx : Nonempty X := ⟨x⟩
  simp only [adjunction, dite_eq_left hx, NormalProjection.adjunction_apply]
  change (h.normalProjection hi hinj).jacobian
      (h.chosenEquiv (Classical.choice hx)) x * (h.normalProjection hi hinj).jacobian e y =
    (h.normalProjection hi hinj).jacobian
      (h.chosenEquiv (Classical.choice hx)) y * (h.normalProjection hi hinj).jacobian e x
  rw [h.jacobianChange hi hinj e (h.chosenEquiv (Classical.choice hx)) x,
    h.jacobianChange hi hinj e (h.chosenEquiv (Classical.choice hx)) y]
  ring

/-- The coefficients of the chosen normal-line isomorphism and of the comparison
for any model identification have the same ratio at any two points. -/
theorem normalIso_mul_eq (e : E ≃ₗ[ℂ] F × ℂ) (x y : X) :
    (h.normalIso hi hinj).hom.val x *
        ((normalLineProjection e hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val y =
      (h.normalIso hi hinj).hom.val y *
        ((normalLineProjection e hi hinj).comparisonIso (h.normalProjection hi hinj)).hom.val x := by
  classical
  let hx : Nonempty X := ⟨x⟩
  simp only [normalIso, dite_eq_left hx]
  have h1 := h.normalChange hi hinj e (h.chosenEquiv (Classical.choice hx)) x
  have h2 := h.normalChange hi hinj e (h.chosenEquiv (Classical.choice hx)) y
  rw [← h1, ← h2]
  ring

end IsSmoothHypersurface

include e hi hinj in
theorem exists_definingSection_of_closedEmbedding (hemb : Topology.IsClosedEmbedding i) :
    ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s (range i) ∧
      Nonempty ((normalLine hi).Iso (L.pullback hi)) ∧
      Nonempty ((((canonicalLine E M).tensor L).pullback hi).Iso (canonicalLine F X)) := by
  have h := isSmoothHypersurface_of_closedEmbedding e hi hemb hinj
  exact ⟨_,_,h.isDefiningSection,⟨h.normalIso hi hinj⟩,⟨h.adjunction hi hinj⟩⟩

end ComplexGeometry
