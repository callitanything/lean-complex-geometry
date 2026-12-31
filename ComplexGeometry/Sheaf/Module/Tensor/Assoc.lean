module

public import ComplexGeometry.Sheaf.Module.Hom.Maps

/-!
# Associativity of the tensor product

A map out of a tensor product is a map into a sheaf of homomorphisms. This
gives maps out of a triple product from their values on products of sections.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {A B C D : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V W : Opens X}

/-- A bilinear map as a map from the first factor to homomorphisms of the second. -/
def HolomorphicModule.SectionBilinear.curry (β : SectionBilinear A B C) : A ⟶ moduleHom B C :=
  ofSections A
    (fun U ↦
      { toFun := fun a ↦ homSection (fun V h ↦ β.map V (restrict A h a)) fun h k b ↦ by
          rw [β.restrict_map,restrict_restrict]
        map_add' := fun a a' ↦ hom_section_ext fun V h b ↦ by
          change β.map V (restrict A h (a + a')) b = _
          rw [map_add,map_add]
          rfl
        map_smul' := fun r a ↦ hom_section_ext fun V h b ↦ by
          change β.map V (restrict A h (r • a)) b =
            holomorphicRestrict (E := E) h r • β.map V (restrict A h a) b
          rw [LinearMap.map_smulₛₗ,map_smul]
          rfl })
    fun h a ↦ hom_section_ext fun V i b ↦ by
      change β.map V (restrict A (i.trans h) a) b = β.map V (restrict A i (restrict A h a)) b
      rw [restrict_restrict]

theorem HolomorphicModule.SectionBilinear.homAt_curry (β : SectionBilinear A B C) (a : onOpen A U)
    (h : V ≤ U) (b : onOpen B V) :
    homAt (β.curry.val.app (op U) a) h b = β.map V (restrict A h a) b := rfl

/-- The bilinear map of a map out of a tensor product. -/
def HolomorphicModule.SectionBilinear.ofHom (f : moduleTensor A B ⟶ C) : SectionBilinear A B C where
  map U := (sectionTensorLinear A B U).compr₂ (f.val.app (op U)).hom
  restrict_map h a b := (restrict_app f h _).trans
    (congrArg (f.val.app (op _)) (restrict_sectionTensor h a b))

/-- Maps out of a triple product are determined on products of sections. -/
theorem moduleTensor_triple_ext {f g : moduleTensor (moduleTensor A B) C ⟶ D}
    (h : ∀ (U : Opens X) (a : onOpen A U) (b : onOpen B U) (c : onOpen C U),
      f.val.app (op U) (sectionTensor (sectionTensor a b) c) =
        g.val.app (op U) (sectionTensor (sectionTensor a b) c)) : f = g := by
  have hc : (SectionBilinear.ofHom f).curry = (SectionBilinear.ofHom g).curry :=
    moduleTensor_hom_ext fun U a b ↦ hom_section_ext fun V i c ↦ by
      change f.val.app (op V) (sectionTensor (restrict _ i (sectionTensor a b)) c) =
        g.val.app (op V) (sectionTensor (restrict _ i (sectionTensor a b)) c)
      rw [restrict_sectionTensor]
      exact h V _ _ c
  refine moduleTensor_hom_ext fun U t c ↦ ?_
  have h₁ := congrArg (fun k : moduleTensor A B ⟶ moduleHom C D ↦
    homAt (k.val.app (op U) t) le_rfl c) hc
  change f.val.app (op U) (sectionTensor (restrict _ le_rfl t) c) =
    g.val.app (op U) (sectionTensor (restrict _ le_rfl t) c) at h₁
  rwa [restrict_self] at h₁

variable (A B C) in
/-- For sections `a` and `b`, the homomorphism `c ↦ a ⊗ (b ⊗ c)`. -/
def moduleTensorAssocCurry : moduleTensor A B ⟶ moduleHom C (moduleTensor A (moduleTensor B C)) :=
  SectionBilinear.lift
    { map := fun U ↦ LinearMap.mk₂ (HolomorphicFunction E U)
        (fun a b ↦ homSection
          (fun V h ↦ (sectionTensorLinear A (moduleTensor B C) V (restrict A h a)).comp
            (sectionTensorLinear B C V (restrict B h b)))
          (fun h k c ↦ by
            change restrict _ k (sectionTensor (restrict A h a) (sectionTensor (restrict B h b) c)) =
              sectionTensor (restrict A (k.trans h) a)
                (sectionTensor (restrict B (k.trans h) b) (restrict C k c))
            rw [restrict_sectionTensor,restrict_sectionTensor,restrict_restrict,restrict_restrict]))
        (fun a a' b ↦ hom_section_ext fun V h c ↦ by
          change sectionTensorLinear A (moduleTensor B C) V (restrict A h (a + a')) _ = _
          rw [map_add,map_add]
          rfl)
        (fun r a b ↦ hom_section_ext fun V h c ↦ by
          change sectionTensorLinear A (moduleTensor B C) V (restrict A h (r • a)) _ =
            holomorphicRestrict (E := E) h r • sectionTensor _ _
          rw [LinearMap.map_smulₛₗ,map_smul]
          rfl)
        (fun a b b' ↦ hom_section_ext fun V h c ↦ by
          change sectionTensorLinear A (moduleTensor B C) V _
            (sectionTensorLinear B C V (restrict B h (b + b')) c) = _
          rw [map_add,map_add,LinearMap.add_apply,map_add]
          rfl)
        (fun r a b ↦ hom_section_ext fun V h c ↦ by
          change sectionTensorLinear A (moduleTensor B C) V _
            (sectionTensorLinear B C V (restrict B h (r • b)) c) =
              holomorphicRestrict (E := E) h r • sectionTensor _ _
          rw [LinearMap.map_smulₛₗ,map_smul,LinearMap.smul_apply,map_smul]
          rfl)
      restrict_map := fun h a b ↦ hom_section_ext fun V i c ↦ by
        change sectionTensor (restrict A (i.trans h) a) (sectionTensor (restrict B (i.trans h) b) c) =
          sectionTensor (restrict A i (restrict A h a))
            (sectionTensor (restrict B i (restrict B h b)) c)
        rw [restrict_restrict,restrict_restrict] }

variable (A B C) in
/-- The map `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`. -/
def moduleTensorAssocHom :
    moduleTensor (moduleTensor A B) C ⟶ moduleTensor A (moduleTensor B C) :=
  moduleTensorMap (moduleTensorAssocCurry A B C) (𝟙 C) ≫ (moduleTensorComm _ _).hom ≫ moduleHomEval C _

theorem moduleTensorAssocHom_sectionTensor (a : onOpen A U) (b : onOpen B U) (c : onOpen C U) :
    (moduleTensorAssocHom A B C).val.app (op U) (sectionTensor (sectionTensor a b) c) =
      sectionTensor a (sectionTensor b c) := by
  let T := moduleTensor A (moduleTensor B C)
  change (moduleHomEval C T).val.app (op U) ((moduleTensorComm _ C).hom.val.app (op U)
    ((moduleTensorMap (moduleTensorAssocCurry A B C) (𝟙 C)).val.app (op U)
      (sectionTensor (sectionTensor a b) c))) = _
  rw [moduleTensorMap_sectionTensor,moduleTensorComm_sectionTensor]
  refine (moduleHomEval_sectionTensor _ _).trans ?_
  refine (congrArg (fun u : onOpen (moduleHom C T) U ↦ homAt u le_rfl c)
    (SectionBilinear.lift_sectionTensor _ a b)).trans ?_
  change sectionTensor (restrict A le_rfl a) (sectionTensor (restrict B le_rfl b) c) = _
  rw [restrict_self,restrict_self]

variable (A B C) in
/-- The map `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c`, by cyclic exchange of the factors. -/
def moduleTensorAssocInv :
    moduleTensor A (moduleTensor B C) ⟶ moduleTensor (moduleTensor A B) C :=
  (moduleTensorComm A _).hom ≫ moduleTensorAssocHom B C A ≫ (moduleTensorComm B _).hom ≫
    moduleTensorAssocHom C A B ≫ (moduleTensorComm C _).hom

theorem moduleTensorAssocInv_sectionTensor (a : onOpen A U) (b : onOpen B U) (c : onOpen C U) :
    (moduleTensorAssocInv A B C).val.app (op U) (sectionTensor a (sectionTensor b c)) =
      sectionTensor (sectionTensor a b) c := by
  change (moduleTensorComm C _).hom.val.app (op U) ((moduleTensorAssocHom C A B).val.app (op U)
    ((moduleTensorComm B _).hom.val.app (op U) ((moduleTensorAssocHom B C A).val.app (op U)
      ((moduleTensorComm A _).hom.val.app (op U) (sectionTensor a (sectionTensor b c)))))) = _
  rw [moduleTensorComm_sectionTensor,moduleTensorAssocHom_sectionTensor,
    moduleTensorComm_sectionTensor,moduleTensorAssocHom_sectionTensor,
    moduleTensorComm_sectionTensor]

variable (A B C) in
/-- Associativity of the tensor product. -/
def moduleTensorAssoc :
    moduleTensor (moduleTensor A B) C ≅ moduleTensor A (moduleTensor B C) where
  hom := moduleTensorAssocHom A B C
  inv := moduleTensorAssocInv A B C
  hom_inv_id := moduleTensor_triple_ext fun U a b c ↦
    (congrArg ((moduleTensorAssocInv A B C).val.app (op U))
      (moduleTensorAssocHom_sectionTensor a b c)).trans (moduleTensorAssocInv_sectionTensor a b c)
  inv_hom_id := by
    have h : (moduleTensorComm (moduleTensor B C) A).hom ≫ moduleTensorAssocInv A B C ≫
        moduleTensorAssocHom A B C = (moduleTensorComm (moduleTensor B C) A).hom :=
      moduleTensor_triple_ext fun U b c a ↦ by
        change (moduleTensorAssocHom A B C).val.app (op U) ((moduleTensorAssocInv A B C).val.app
          (op U) ((moduleTensorComm _ A).hom.val.app (op U) (sectionTensor (sectionTensor b c) a))) =
            (moduleTensorComm _ A).hom.val.app (op U) (sectionTensor (sectionTensor b c) a)
        rw [moduleTensorComm_sectionTensor,moduleTensorAssocInv_sectionTensor,
          moduleTensorAssocHom_sectionTensor]
    exact (cancel_epi (moduleTensorComm (moduleTensor B C) A).hom).mp
      (h.trans (Category.comp_id _).symm)

theorem moduleTensorAssoc_sectionTensor (a : onOpen A U) (b : onOpen B U) (c : onOpen C U) :
    (moduleTensorAssoc A B C).hom.val.app (op U) (sectionTensor (sectionTensor a b) c) =
      sectionTensor a (sectionTensor b c) := moduleTensorAssocHom_sectionTensor a b c

/-- Maps out of `A ⊗ (B ⊗ C)` agree if they agree on products of three sections. -/
theorem moduleTensor_triple_ext_right {f g : moduleTensor A (moduleTensor B C) ⟶ D}
    (h : ∀ (U : Opens X) (a : onOpen A U) (b : onOpen B U) (c : onOpen C U),
      f.val.app (op U) (sectionTensor a (sectionTensor b c)) =
        g.val.app (op U) (sectionTensor a (sectionTensor b c))) : f = g := by
  apply (cancel_epi (moduleTensorAssoc A B C).hom).mp
  refine moduleTensor_triple_ext fun U a b c ↦ ?_
  have hs := moduleTensorAssoc_sectionTensor a b c
  exact (congrArg (f.val.app (op U)) hs).trans ((h U a b c).trans
    (congrArg (g.val.app (op U)) hs).symm)

theorem moduleTensorAssoc_natural {A' B' C' : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') :
    moduleTensorMap (moduleTensorMap f g) k ≫ (moduleTensorAssoc A' B' C').hom =
      (moduleTensorAssoc A B C).hom ≫ moduleTensorMap f (moduleTensorMap g k) :=
  moduleTensor_triple_ext fun U a b c ↦ by
    change (moduleTensorAssoc A' B' C').hom.val.app (op U)
      ((moduleTensorMap (moduleTensorMap f g) k).val.app (op U)
        (sectionTensor (sectionTensor a b) c)) =
          (moduleTensorMap f (moduleTensorMap g k)).val.app (op U)
            ((moduleTensorAssoc A B C).hom.val.app (op U) (sectionTensor (sectionTensor a b) c))
    rw [moduleTensorAssoc_sectionTensor,moduleTensorMap_sectionTensor,
      moduleTensorMap_sectionTensor,moduleTensorAssoc_sectionTensor,
      moduleTensorMap_sectionTensor,moduleTensorMap_sectionTensor]

end ComplexGeometry
