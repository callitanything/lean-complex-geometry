module

public import ComplexGeometryHRR.CotangentSection

@[expose] public section

/-! Evaluate the actual ANNS dual section as an original cotangent section. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold Filter CategoryTheory Opposite
open scoped ContDiff Manifold Topology
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The valuewise inverse comparison, linear over holomorphic functions. -/
def cotangentSectionToCore (U : Opens X) :
    ((Tangent.cotangent (pure E X e)).data.sheaf).val.obj (op U) →ₗ[
      (coordinateAtlas E X e).scalarSheaf.obj.obj (op U)]
        (changeBase E X e (HolomorphicDeRham.cotangent E X)).val.obj (op U) where
  toFun s := by
    let P := (Tangent.cotangent (pure E X e)).data
    let f : U → E →L[ℂ] ℂ := fun y ↦ (covectorModelEquiv E e).symm (P.predicate.ev s y)
    have hf : P.IsSection U (fun y ↦ covectorModelEquiv E e (f y)) := by
      have hh := P.ev_section s
      convert hh using 1
      funext y
      exact (covectorModelEquiv E e).apply_symm_apply _
    exact ⟨f, (cotangent_section_iff E X e U f).mp hf⟩
  map_add' s t := by
    apply Subtype.ext
    funext y
    change (covectorModelEquiv E e).symm
      ((Tangent.cotangent (pure E X e)).data.predicate.ev s y +
        (Tangent.cotangent (pure E X e)).data.predicate.ev t y) = _
    exact map_add _ _ _
  map_smul' a s := by
    apply Subtype.ext
    funext y
    change (covectorModelEquiv E e).symm
      (a.val y • (Tangent.cotangent (pure E X e)).data.predicate.ev s y) = _
    exact map_smul _ _ _

end IndexInterop
