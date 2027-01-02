module

public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeZero
public import ComplexGeometry.Sheaf.Module.Tensor.Frame

/-!
# Holomorphic forms with coefficients in a module

The sheaf `Ωᵖ ⊗ N` is the tensor product over holomorphic functions, for any
module `N`. A local frame of `N` identifies its sections with tuples of
holomorphic `p`-forms. In degree zero it is isomorphic to `N`.
-/

public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry.HolomorphicForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HolomorphicModule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] (p : ℕ)
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
  {N' N'' : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V : Opens X}

/-- Holomorphic `p`-forms with coefficients in `N`. -/
@[expose] def coefficientSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  moduleTensor (moduleSheaf E X p) N

variable {N} in
/-- A map of the coefficients. -/
@[expose] def coefficientMap (f : N ⟶ N') : coefficientSheaf p N ⟶ coefficientSheaf p N' :=
  moduleTensorMap (𝟙 _) f

theorem coefficientMap_id : coefficientMap p (𝟙 N) = 𝟙 _ := moduleTensorMap_id _ N

variable {N} in
theorem coefficientMap_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    coefficientMap p (f ≫ g) = coefficientMap p f ≫ coefficientMap p g := by
  have h := moduleTensorMap_comp (𝟙 (moduleSheaf E X p)) (𝟙 _) f g
  rw [Category.comp_id] at h
  exact h

variable {p N} in
/-- The product of a form and a section. -/
@[expose] def formTensor (w : sections E p U) (b : onOpen N U) : onOpen (coefficientSheaf p N) U :=
  sectionTensor (A := moduleSheaf E X p) w b

variable {p N} in
/-- Multiplication of the form factor multiplies the tensor section. -/
theorem smul_formTensor (g : HolomorphicFunction E U) (w : sections E p U) (b : onOpen N U) :
    formTensor (g • w) b = g • formTensor w b :=
  smul_sectionTensor (A := moduleSheaf E X p) g w b

variable {p N} in
/-- Multiplication of the coefficient factor multiplies the tensor section. -/
theorem formTensor_smul (g : HolomorphicFunction E U) (w : sections E p U) (b : onOpen N U) :
    formTensor w (g • b) = g • formTensor w b :=
  sectionTensor_smul (A := moduleSheaf E X p) g w b

variable {p N} in
/-- Restriction of a form tensor restricts each factor. -/
theorem restrict_formTensor (h : V ≤ U) (w : sections E p U) (b : onOpen N U) :
    HolomorphicModule.restrict (coefficientSheaf p N) h (formTensor w b) =
      formTensor (HolomorphicForm.restrict h w) (HolomorphicModule.restrict N h b) :=
  restrict_sectionTensor (A := moduleSheaf E X p) h w b

variable {N} in
theorem coefficientMap_formTensor (f : N ⟶ N') (w : sections E p U) (b : onOpen N U) :
    (coefficientMap p f).val.app (op U) (formTensor w b) = formTensor w (f.val.app (op U) b) :=
  moduleTensorMap_sectionTensor (𝟙 (moduleSheaf E X p)) f w b

variable {N} in
/-- In a frame of the coefficients, forms are tuples of scalar forms. -/
@[expose] def coefficientFrameEquiv {I : Type} [Fintype I] {s : I → onOpen N U} (hs : IsFreeTuple s)
    (h : V ≤ U) :
    (I → sections E p V) ≃ₗ[HolomorphicFunction E V] onOpen (coefficientSheaf p N) V :=
  frameTensorEquiv (moduleSheaf E X p) hs h

variable {N} in
theorem coefficientFrameEquiv_apply {I : Type} [Fintype I] {s : I → onOpen N U}
    (hs : IsFreeTuple s) (h : V ≤ U) (w : I → sections E p V) :
    coefficientFrameEquiv p hs h w = ∑ i, formTensor (w i) (HolomorphicModule.restrict N h (s i)) :=
  frameTensorEquiv_apply (A := moduleSheaf E X p) hs h w

/-- Forms of degree zero with coefficients in `N` are sections of `N`. -/
@[expose] def coefficientZeroIso : coefficientSheaf 0 N ≅ N :=
  moduleTensorIso (zeroIso E X).symm (Iso.refl N) ≪≫ unitModuleTensor N

theorem coefficientZeroIso_formTensor (g : HolomorphicFunction E U) (b : onOpen N U) :
    (coefficientZeroIso N).hom.val.app (op U) (formTensor (zeroSectionsEquiv U g) b) = g • b := by
  have h := moduleTensorMap_sectionTensor (zeroIso E X).inv (𝟙 N)
    (zeroSectionsEquiv U g) b
  rw [zeroIso_inv_app,LinearEquiv.symm_apply_apply] at h
  exact (congrArg ((unitModuleTensor N).hom.val.app (op U)) h).trans
    (unitModuleTensor_sectionTensor g b)

variable {N} in
theorem coefficientZeroIso_natural (f : N ⟶ N') :
    coefficientMap 0 f ≫ (coefficientZeroIso N').hom = (coefficientZeroIso N).hom ≫ f := by
  change moduleTensorMap (𝟙 _) f ≫ moduleTensorMap (zeroIso E X).inv (𝟙 N') ≫ _ =
    (moduleTensorMap (zeroIso E X).inv (𝟙 N) ≫ _) ≫ f
  have h := unitModuleTensor_natural (E := E) (X := X) f
  rw [← Category.assoc,← moduleTensorMap_comp,Category.id_comp,Category.comp_id,
    Category.assoc,← h,← Category.assoc,← moduleTensorMap_comp,Category.comp_id,Category.id_comp]

end ComplexGeometry.HolomorphicForm
