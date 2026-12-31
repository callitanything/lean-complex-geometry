module

public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ComplexGeometry.Sheaf.Module.Tensor.Ringed
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterII.InternalHomProjective

/-!
# Tensor products and the change of the structure sheaf

The isomorphism between the two sheaves of holomorphic functions is
compatible with tensor products. It sends products of sections to products
of the same sections.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent
open ANNS.ChapterII.Ringed.Descent.Frame
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite HolomorphicModule RingedTensor

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (A B : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- The product of the modules after the change of the structure sheaf. -/
abbrev changedTensor : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
  (Modules.tensor (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e B)).obj (changeBase E M e A)

/-- Products of sections, bilinear for the changed scalars. -/
def baseChangeBilinear : Bilinear (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e A) (changeBase E M e B) (changeBase E M e (moduleTensor A B)) where
  map U := LinearMap.mk₂ _ (fun a b ↦ sectionTensor (E := E) (A := A) (B := B) (U := U) a b)
    (fun a a' b ↦ LinearMap.congr_fun ((sectionTensorLinear A B U).map_add a a') b)
    (fun r a b ↦ LinearMap.congr_fun ((sectionTensorLinear A B U).map_smul
      (functionsEquiv E M e U r) a) b)
    (fun a b b' ↦ (sectionTensorLinear A B U a).map_add b b')
    (fun r a b ↦ (sectionTensorLinear A B U a).map_smul (functionsEquiv E M e U r) b)
  natural h a b := restrict_sectionTensor h a b

/-- The comparison map, linear for the changed scalars. -/
def baseChangeMap : changedTensor E M e A B ⟶ changeBase E M e (moduleTensor A B) :=
  (baseChangeBilinear E M e A B).lift

theorem baseChangeMap_pure (U : Opens M) (a : onOpen A U) (b : onOpen B U) :
    (baseChangeMap E M e A B).val.app (op U) (pureTensor
      (X := InternalHom.space (coordinateAtlas E M e).functions)
      (M := changeBase E M e A) (N := changeBase E M e B) (U := U) a b) = sectionTensor a b :=
  (baseChangeBilinear E M e A B).lift_pure a b

/-- The changed product, with the original scalars. -/
abbrev restoredTensor : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  (SheafOfModules.restrictScalars (structureIso E M e).inv).obj (changedTensor E M e A B)

/-- Products of sections of the changed modules, on the original sections. -/
def changedPure {U : Opens M} (a : onOpen A U) (b : onOpen B U) :
    onOpen (restoredTensor E M e A B) U :=
  pureTensor (X := InternalHom.space (coordinateAtlas E M e).functions)
    (M := changeBase E M e A) (N := changeBase E M e B) (U := U) a b

theorem changedPure_smul_left {U : Opens M} (r : HolomorphicFunction E U) (a : onOpen A U)
    (b : onOpen B U) : changedPure E M e A B (r • a) b = r • changedPure E M e A B a b := by
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let k : ANNS.ChapterII.Ringed.Descent.R X U := (functionsEquiv E M e U).symm r
  let a' : sec (X := X) (changeBase E M e A) U := a
  let b' : sec (X := X) (changeBase E M e B) U := b
  have hr : k • a' = (show sec (X := X) (changeBase E M e A) U from r • a) := by
    change functionsEquiv E M e U ((functionsEquiv E M e U).symm r) • a = r • a
    rw [RingEquiv.apply_symm_apply]
  have h : pureTensor (X := X) (k • a') b' = k • pureTensor (X := X) a' b' :=
    (congrArg (toTensor (X := X) _ _ U) (TensorProduct.smul_tmul' k a' b').symm).trans
      ((toTensor (X := X) _ _ U).map_smul k _)
  exact (congrArg (fun c ↦ pureTensor (X := X) c b') hr).symm.trans h

theorem changedPure_smul_right {U : Opens M} (r : HolomorphicFunction E U) (a : onOpen A U)
    (b : onOpen B U) : changedPure E M e A B a (r • b) = r • changedPure E M e A B a b := by
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let k : ANNS.ChapterII.Ringed.Descent.R X U := (functionsEquiv E M e U).symm r
  let a' : sec (X := X) (changeBase E M e A) U := a
  let b' : sec (X := X) (changeBase E M e B) U := b
  have hr : k • b' = (show sec (X := X) (changeBase E M e B) U from r • b) := by
    change functionsEquiv E M e U ((functionsEquiv E M e U).symm r) • b = r • b
    rw [RingEquiv.apply_symm_apply]
  have h : pureTensor (X := X) a' (k • b') = k • pureTensor (X := X) a' b' :=
    (congrArg (toTensor (X := X) _ _ U) (TensorProduct.tmul_smul k a' b')).trans
      ((toTensor (X := X) _ _ U).map_smul k _)
  exact (congrArg (fun c ↦ pureTensor (X := X) a' c) hr).symm.trans h

/-- Products after the change, bilinear for the original scalars. -/
def baseRestoreBilinear : SectionBilinear A B (restoredTensor E M e A B) where
  map U := LinearMap.mk₂ _ (fun a b ↦ changedPure E M e A B (U := U) a b)
    (fun _ _ _ ↦ (congrArg (toTensor (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e A) (changeBase E M e B) U) (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _))
    (changedPure_smul_left E M e A B)
    (fun _ _ _ ↦ (congrArg (toTensor (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e A) (changeBase E M e B) U) (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _))
    (changedPure_smul_right E M e A B)
  restrict_map h _ _ := pureTensor_res (X := InternalHom.space (coordinateAtlas E M e).functions) h _ _

/-- The map back, linear for the original scalars. It is inverse to the
comparison map on the underlying additive sheaves. -/
def baseRestoreMap : moduleTensor A B ⟶ restoredTensor E M e A B :=
  (baseRestoreBilinear E M e A B).lift

theorem baseRestoreMap_pure (U : Opens M) (a : onOpen A U) (b : onOpen B U) :
    (baseRestoreMap E M e A B).val.app (op U) (sectionTensor a b) = pureTensor
      (X := InternalHom.space (coordinateAtlas E M e).functions)
      (M := changeBase E M e A) (N := changeBase E M e B) (U := U) a b :=
  (baseRestoreBilinear E M e A B).lift_sectionTensor a b

theorem isIso_baseChangeMap : IsIso (baseChangeMap E M e A B) := by
  let f := (SheafOfModules.toSheaf _).map (baseChangeMap E M e A B)
  let g : (SheafOfModules.toSheaf _).obj (changeBase E M e (moduleTensor A B)) ⟶
      (SheafOfModules.toSheaf _).obj (changedTensor E M e A B) :=
    (SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).map (baseRestoreMap E M e A B)
  have h₁ : f ≫ g = 𝟙 _ := by
    apply additive_ext
    intro U a b
    exact (congrArg ((baseRestoreMap E M e A B).val.app (op U))
      (baseChangeMap_pure E M e A B U a b)).trans (baseRestoreMap_pure E M e A B U a b)
  have h₂ : g ≫ f = 𝟙 _ := by
    apply moduleTensor_additive_ext (A := A) (B := B)
    intro U a b
    exact (congrArg ((baseChangeMap E M e A B).val.app (op U))
      (baseRestoreMap_pure E M e A B U a b)).trans (baseChangeMap_pure E M e A B U a b)
  have : IsIso f := ⟨g,h₁,h₂⟩
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf _)

/-- Changing the structure sheaf commutes with tensor products. -/
def baseChangeTensorIso : changedTensor E M e A B ≅ changeBase E M e (moduleTensor A B) :=
  have := isIso_baseChangeMap E M e A B
  asIso (baseChangeMap E M e A B)

theorem baseChangeTensorIso_inv_sectionTensor (U : Opens M) (a : onOpen A U) (b : onOpen B U) :
    (baseChangeTensorIso E M e A B).inv.val.app (op U) (sectionTensor a b) = pureTensor
      (X := InternalHom.space (coordinateAtlas E M e).functions)
      (M := changeBase E M e A) (N := changeBase E M e B) (U := U) a b := by
  let I := baseChangeTensorIso E M e A B
  let t : (changedTensor E M e A B).val.obj (op U) := pureTensor
    (X := InternalHom.space (coordinateAtlas E M e).functions)
    (M := changeBase E M e A) (N := changeBase E M e B) (U := U) a b
  have h : I.inv.val.app (op U) (I.hom.val.app (op U) t) = t :=
    congrArg (fun f : changedTensor E M e A B ⟶ changedTensor E M e A B ↦
      (f.val.app (op U)).hom t) I.hom_inv_id
  exact (congrArg (I.inv.val.app (op U)) (baseChangeMap_pure E M e A B U a b)).symm.trans h

variable {A B} in
/-- Maps out of the product with changed scalars agree if they agree on
products of sections. -/
theorem changeBase_moduleTensor_hom_ext {P : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf}
    {f g : changeBase E M e (moduleTensor A B) ⟶ P}
    (h : ∀ (U : Opens M) (a : onOpen A U) (b : onOpen B U),
      f.val.app (op U) (sectionTensor a b) = g.val.app (op U) (sectionTensor a b)) : f = g := by
  apply (SheafOfModules.toSheaf _).map_injective
  exact moduleTensor_additive_ext (A := A) (B := B) h

end ComplexGeometry.ANNSComparison
