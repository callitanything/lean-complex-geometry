module

public import ComplexGeometry.Sheaf.HolomorphicForm.Coefficients
public import ComplexGeometry.Sheaf.HolomorphicForm.TopDegree
public import ComplexGeometry.LineBundle.Tensor.ModuleTensor

/-!
# Top forms with coefficients

In top degree `Ωⁿ ⊗ N` is the tensor product of the canonical module and
`N`. For a line bundle `L` it is the module of `K ⊗ L`. Both isomorphisms
evaluate a form on a chosen basis of the model space. A change of basis
multiplies them by the determinant in `topEquiv_change`. The model and manifold lie in
`Type` as required by the sheaf of holomorphic forms.
-/

public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite Module
open scoped Manifold ContDiff

namespace ComplexGeometry.HolomorphicForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HolomorphicModule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {n : ℕ}
  (e : Basis (Fin n) ℂ E) (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {U : Opens X}

/-- Top forms with coefficients in `N`, by evaluation on the basis. -/
@[expose] def coefficientTopIso : coefficientSheaf n N ≅ moduleTensor (canonicalLine E X).moduleSheaf N :=
  moduleTensorIso (topIso X e) (Iso.refl N)

/-- Evaluation on top forms with coefficients sends a pure tensor to the tensor of its value
and the coefficient section. -/
theorem coefficientTopIso_formTensor (w : sections E n U) (b : onOpen N U) :
    (coefficientTopIso e N).hom.val.app (op U) (formTensor w b) =
      sectionTensor (A := (canonicalLine E X).moduleSheaf) (topSectionsEquiv e U w) b :=
  (moduleTensorMap_sectionTensor (A := moduleSheaf E X n) (topIso X e).hom (𝟙 N) w b).trans
    (congrArg (fun a : onOpen (canonicalLine E X).moduleSheaf U ↦ sectionTensor a b)
      (topIso_hom_app e U w))

variable {ι : Type*} (L : LineCocycle E X ι)

/-- Top forms with values in a line bundle are sections of `K ⊗ L`. -/
@[expose] def coefficientLineIso : coefficientSheaf n L.moduleSheaf ≅
    ((canonicalLine E X).tensor L).moduleSheaf :=
  coefficientTopIso e L.moduleSheaf ≪≫ (canonicalLine E X).tensorModuleIso L

/-- The value is the evaluation of the form times the section. -/
theorem coefficientLineIso_formTensor (w : sections E n U) (b : L.sectionsOn U) (y : U) :
    (show ((canonicalLine E X).tensor L).sectionsOn U from
      (coefficientLineIso e L).hom.val.app (op U) (formTensor (N := L.moduleSheaf) w b)).val y =
        w.val y e * b.val y := by
  have h := (congrArg (((canonicalLine E X).tensorModuleIso L).hom.val.app (op U))
    (coefficientTopIso_formTensor e L.moduleSheaf w b)).trans
      ((canonicalLine E X).tensorModuleIso_sectionTensor L (topSectionsEquiv e U w) b)
  exact congrArg (fun s : ((canonicalLine E X).tensor L).sectionsOn U ↦ s.val y) h

end ComplexGeometry.HolomorphicForm
