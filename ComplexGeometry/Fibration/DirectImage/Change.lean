module

import ComplexGeometry.LineBundle.Tensor.EvaluationChange
import ComplexGeometry.Fibration.DirectImage.Adjunction
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.LineBundle.Tensor.Adjoint

/-!
# Transport of evaluation under a change of direct image presentation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

namespace LineCocycle

variable {E F ι κ ν μ : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : LineCocycle F B ι} {C : LineCocycle F B κ}
  {K : LineCocycle E X ν} {N : LineCocycle E X μ}
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)
  (γ : C.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

/-- On pulling back the transition between two presentations of a direct
image, the two evaluation maps agree. -/
theorem evaluationHom_change :
    (evaluationHom hp α.hom).comp
      ((isoOfModuleIso (γ ≪≫ α.symm)).hom.pullback hp) = evaluationHom hp γ.hom := by
  let u : C.Iso A := isoOfModuleIso (γ ≪≫ α.symm)
  have hu : u.hom.moduleMap = γ.hom ≫ α.inv :=
    (homEquivModuleMap C A).apply_symm_apply _
  rw [← evaluationHom_comp_moduleMap]
  change evaluationHom hp (u.hom.moduleMap ≫ α.hom) = _
  rw [hu,Category.assoc,α.inv_hom_id,Category.comp_id]

/-- Transport a tensor formula to an arbitrary presentation of the
direct image, preserving the exact evaluation map. -/
theorem exists_tensorIso_of_evaluation {ψ : ((A.pullback hp).tensor N).Iso K}
    {t : N.sections} (he : ψ.toHomLine.sectionsEquiv t = evaluationHom hp α.hom) :
    ∃ f : ((C.pullback hp).tensor N).Iso K,
      f.toHomLine.sectionsEquiv t = evaluationHom hp γ.hom := by
  let u : C.Iso A := isoOfModuleIso (γ ≪≫ α.symm)
  refine ⟨((u.pullback hp).tensor (Iso.refl N)).trans ψ,?_⟩
  rw [Iso.toHomLine_tensor_trans_sections]
  change (show (A.pullback hp).Hom K from ψ.toHomLine.sectionsEquiv t).comp
    (u.hom.pullback hp) = _
  rw [he]
  exact evaluationHom_change hp α γ

end LineCocycle

end ComplexGeometry
