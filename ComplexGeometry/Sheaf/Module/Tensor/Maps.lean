module

public import ComplexGeometry.Sheaf.Module.Tensor.Basic

/-!
# Maps, symmetry and units of the tensor product

All maps are given by bilinear maps on sections and are determined by their
values on products of sections.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite
open scoped Manifold ContDiff TensorProduct

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {A B A' B' C : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V : Opens X}

namespace HolomorphicModule

variable (A B U) in
/-- The product of sections is bilinear over holomorphic functions. -/
def sectionTensorLinear : onOpen A U →ₗ[HolomorphicFunction E U]
    onOpen B U →ₗ[HolomorphicFunction E U] onOpen (moduleTensor A B) U :=
  TensorProduct.curry (toModuleTensor A B U)

theorem sectionTensorLinear_apply (a : onOpen A U) (b : onOpen B U) :
    sectionTensorLinear A B U a b = sectionTensor a b := rfl

theorem smul_sectionTensor (g : HolomorphicFunction E U) (a : onOpen A U) (b : onOpen B U) :
    sectionTensor (g • a) b = g • sectionTensor a b :=
  LinearMap.congr_fun ((sectionTensorLinear A B U).map_smul g a) b

theorem sectionTensor_smul (g : HolomorphicFunction E U) (a : onOpen A U) (b : onOpen B U) :
    sectionTensor a (g • b) = g • sectionTensor a b :=
  (sectionTensorLinear A B U a).map_smul g b

theorem restrict_sectionTensor (h : V ≤ U) (a : onOpen A U) (b : onOpen B U) :
    restrict (moduleTensor A B) h (sectionTensor a b) =
      sectionTensor (restrict A h a) (restrict B h b) :=
  restrict_toModuleTensor h (a ⊗ₜ b)

/-- A map of modules commutes with restriction. -/
theorem restrict_app (f : A ⟶ B) (h : V ≤ U) (a : onOpen A U) :
    restrict B h (f.val.app (op U) a) = f.val.app (op V) (restrict A h a) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op a).symm

/-- Maps out of the product agree if they agree on products of sections. -/
theorem moduleTensor_hom_ext {f g : moduleTensor A B ⟶ C}
    (h : ∀ (U : Opens X) (a : onOpen A U) (b : onOpen B U),
      f.val.app (op U) (sectionTensor a b) = g.val.app (op U) (sectionTensor a b)) : f = g :=
  (SheafOfModules.toSheaf _).map_injective (moduleTensor_additive_ext h)

variable (A) in
/-- Linear maps on sections, compatible with restriction, as a map of modules. -/
def ofSections (f : ∀ U : Opens X, onOpen A U →ₗ[HolomorphicFunction E U] onOpen B U)
    (hf : ∀ {U V : Opens X} (h : V ≤ U) (a : onOpen A U),
      restrict B h (f U a) = f V (restrict A h a)) : A ⟶ B where
  val := { app := fun U ↦ ModuleCat.ofHom (f (unop U))
           naturality := by
            intro U V i
            ext a
            exact (hf i.unop.le a).symm }

end HolomorphicModule

open HolomorphicModule

/-- The tensor product of two maps. -/
def moduleTensorMap (f : A ⟶ A') (g : B ⟶ B') : moduleTensor A B ⟶ moduleTensor A' B' :=
  SectionBilinear.lift
    { map := fun U ↦ (sectionTensorLinear A' B' U).compl₁₂ (f.val.app (op U)).hom (g.val.app (op U)).hom
      restrict_map := fun h a b ↦ (restrict_sectionTensor h _ _).trans
        (congrArg₂ sectionTensor (restrict_app f h a) (restrict_app g h b)) }

theorem moduleTensorMap_sectionTensor (f : A ⟶ A') (g : B ⟶ B') (a : onOpen A U) (b : onOpen B U) :
    (moduleTensorMap f g).val.app (op U) (sectionTensor a b) =
      sectionTensor (f.val.app (op U) a) (g.val.app (op U) b) :=
  SectionBilinear.lift_sectionTensor _ a b

variable (A B) in
theorem moduleTensorMap_id : moduleTensorMap (𝟙 A) (𝟙 B) = 𝟙 (moduleTensor A B) :=
  moduleTensor_hom_ext fun _ a b ↦ moduleTensorMap_sectionTensor (𝟙 A) (𝟙 B) a b

theorem moduleTensorMap_comp {A'' B'' : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    moduleTensorMap (f ≫ f') (g ≫ g') = moduleTensorMap f g ≫ moduleTensorMap f' g' :=
  moduleTensor_hom_ext fun U a b ↦ (moduleTensorMap_sectionTensor _ _ a b).trans
    ((congrArg ((moduleTensorMap f' g').val.app (op U)) (moduleTensorMap_sectionTensor f g a b)).trans
      (moduleTensorMap_sectionTensor f' g' _ _)).symm

theorem moduleTensorMap_exchange (f : A ⟶ A') (g : B ⟶ B') :
    moduleTensorMap (𝟙 A) g ≫ moduleTensorMap f (𝟙 B') =
      moduleTensorMap f (𝟙 B) ≫ moduleTensorMap (𝟙 A') g := by
  rw [← moduleTensorMap_comp,← moduleTensorMap_comp]
  simp only [Category.id_comp,Category.comp_id]

/-- The tensor product of two isomorphisms. -/
def moduleTensorIso (f : A ≅ A') (g : B ≅ B') : moduleTensor A B ≅ moduleTensor A' B' where
  hom := moduleTensorMap f.hom g.hom
  inv := moduleTensorMap f.inv g.inv
  hom_inv_id := by rw [← moduleTensorMap_comp,f.hom_inv_id,g.hom_inv_id,moduleTensorMap_id]
  inv_hom_id := by rw [← moduleTensorMap_comp,f.inv_hom_id,g.inv_hom_id,moduleTensorMap_id]

variable (A B) in
/-- Exchange of the two factors, as a map. -/
def moduleTensorSwap : moduleTensor A B ⟶ moduleTensor B A :=
  SectionBilinear.lift
    { map := fun U ↦ (sectionTensorLinear B A U).flip
      restrict_map := fun h a b ↦ restrict_sectionTensor h b a }

theorem moduleTensorSwap_sectionTensor (a : onOpen A U) (b : onOpen B U) :
    (moduleTensorSwap A B).val.app (op U) (sectionTensor a b) = sectionTensor b a :=
  SectionBilinear.lift_sectionTensor _ a b

variable (A B) in
theorem moduleTensorSwap_swap : moduleTensorSwap A B ≫ moduleTensorSwap B A = 𝟙 _ :=
  moduleTensor_hom_ext fun U a b ↦
    (congrArg ((moduleTensorSwap B A).val.app (op U)) (moduleTensorSwap_sectionTensor a b)).trans
      (moduleTensorSwap_sectionTensor b a)

variable (A B) in
/-- Exchange of the two factors. -/
def moduleTensorComm : moduleTensor A B ≅ moduleTensor B A where
  hom := moduleTensorSwap A B
  inv := moduleTensorSwap B A
  hom_inv_id := moduleTensorSwap_swap A B
  inv_hom_id := moduleTensorSwap_swap B A

theorem moduleTensorComm_sectionTensor (a : onOpen A U) (b : onOpen B U) :
    (moduleTensorComm A B).hom.val.app (op U) (sectionTensor a b) = sectionTensor b a :=
  moduleTensorSwap_sectionTensor a b

theorem moduleTensorComm_natural (f : A ⟶ A') (g : B ⟶ B') :
    moduleTensorMap f g ≫ (moduleTensorComm A' B').hom =
      (moduleTensorComm A B).hom ≫ moduleTensorMap g f :=
  moduleTensor_hom_ext fun U a b ↦
    ((congrArg ((moduleTensorComm A' B').hom.val.app (op U))
      (moduleTensorMap_sectionTensor f g a b)).trans (moduleTensorComm_sectionTensor _ _)).trans
    ((congrArg ((moduleTensorMap g f).val.app (op U)) (moduleTensorComm_sectionTensor a b)).trans
      (moduleTensorMap_sectionTensor g f b a)).symm

variable (E X) in
/-- Holomorphic functions as a module over themselves. -/
abbrev unitModule : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  .unit (holomorphicStructureSheaf E X)

/-- A function as a section of the unit module. -/
def functionSection (g : HolomorphicFunction E U) : onOpen (unitModule E X) U := g

theorem sectionTensor_functionSection (a : onOpen A U) (g : HolomorphicFunction E U) :
    sectionTensor a (functionSection g) = sectionTensor (g • a) (functionSection 1) := by
  have hg : g • functionSection (1 : HolomorphicFunction E U) = functionSection g := mul_one g
  rw [smul_sectionTensor,← sectionTensor_smul,hg]

variable (A) in
/-- Holomorphic functions are the unit on the right, by `a ⊗ g ↦ g a`. -/
def moduleTensorUnit : moduleTensor A (unitModule E X) ≅ A where
  hom := SectionBilinear.lift
    { map := fun U ↦ (LinearMap.lsmul (HolomorphicFunction E U) (onOpen A U)).flip
      restrict_map := fun h a g ↦ (restrict A h).map_smulₛₗ g a }
  inv := ofSections A (fun U ↦ (sectionTensorLinear A (unitModule E X) U).flip (functionSection 1))
    (fun h a ↦ restrict_sectionTensor h a (functionSection 1))
  hom_inv_id := moduleTensor_hom_ext fun U a g ↦
    (congrArg (fun c : onOpen A U ↦ sectionTensor c (functionSection 1))
      (SectionBilinear.lift_sectionTensor _ a g)).trans (sectionTensor_functionSection a g).symm
  inv_hom_id := by
    ext U a
    exact (SectionBilinear.lift_sectionTensor _ _ _).trans
      (one_smul (HolomorphicFunction E (unop U : Opens X)) _)

theorem moduleTensorUnit_sectionTensor (a : onOpen A U) (g : HolomorphicFunction E U) :
    (moduleTensorUnit A).hom.val.app (op U) (sectionTensor a (functionSection g)) = g • a :=
  SectionBilinear.lift_sectionTensor _ a (functionSection g)

variable (B) in
/-- Holomorphic functions are the unit on the left. -/
def unitModuleTensor : moduleTensor (unitModule E X) B ≅ B :=
  moduleTensorComm _ B ≪≫ moduleTensorUnit B

theorem unitModuleTensor_sectionTensor (g : HolomorphicFunction E U) (b : onOpen B U) :
    (unitModuleTensor B).hom.val.app (op U) (sectionTensor (functionSection g) b) = g • b :=
  (congrArg ((moduleTensorUnit B).hom.val.app (op U))
    (moduleTensorComm_sectionTensor (functionSection g) b)).trans (moduleTensorUnit_sectionTensor b g)

theorem moduleTensorUnit_natural (f : A ⟶ A') :
    moduleTensorMap f (𝟙 (unitModule E X)) ≫ (moduleTensorUnit A').hom =
      (moduleTensorUnit A).hom ≫ f :=
  moduleTensor_hom_ext fun U a g ↦
    ((congrArg ((moduleTensorUnit A').hom.val.app (op U)) (moduleTensorMap_sectionTensor f _ a g)).trans
      (moduleTensorUnit_sectionTensor _ g)).trans
    ((congrArg (f.val.app (op U)) (moduleTensorUnit_sectionTensor a g)).trans
      ((f.val.app (op U)).hom.map_smul (show HolomorphicFunction E U from g) a)).symm

theorem unitModuleTensor_natural (g : B ⟶ B') :
    moduleTensorMap (𝟙 (unitModule E X)) g ≫ (unitModuleTensor B').hom =
      (unitModuleTensor B).hom ≫ g := by
  change moduleTensorMap _ g ≫ (moduleTensorComm _ B').hom ≫ (moduleTensorUnit B').hom =
    ((moduleTensorComm _ B).hom ≫ (moduleTensorUnit B).hom) ≫ g
  rw [← Category.assoc,moduleTensorComm_natural,Category.assoc,moduleTensorUnit_natural,Category.assoc]

end ComplexGeometry
