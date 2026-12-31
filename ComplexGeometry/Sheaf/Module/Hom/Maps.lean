module

public import ComplexGeometry.Sheaf.Module.Hom.Basic

/-!
# Functoriality and evaluation of homomorphisms

Homomorphisms are contravariant in the source and covariant in the target.
Evaluation is a map `N ⊗ Hom(N,P) → P`, and an element of `P` times a
linear form on `N` is a homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {N P N' P' N'' P'' : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V W : Opens X}

open HolomorphicModule

/-- Composition with maps of the source and of the target. -/
def moduleHomMap (f : N' ⟶ N) (g : P ⟶ P') : moduleHom N P ⟶ moduleHom N' P' :=
  ofSections (moduleHom N P)
    (fun _ ↦
      { toFun := fun u ↦ homSection
          (fun V h ↦ (g.val.app (op V)).hom.comp ((homAt u h).comp (f.val.app (op V)).hom))
          (fun h k a ↦ (restrict_app g k _).trans (congrArg (g.val.app (op _))
            ((restrict_homAt u h k _).trans (congrArg (homAt u (k.trans h)) (restrict_app f k a)))))
        map_add' := fun u v ↦ hom_section_ext fun V h a ↦
          map_add (g.val.app (op V)).hom (homAt u h (f.val.app (op V) a)) (homAt v h (f.val.app (op V) a))
        map_smul' := fun r u ↦ hom_section_ext fun V h a ↦
          map_smul (g.val.app (op V)).hom (holomorphicRestrict (E := E) h r)
            (homAt u h (f.val.app (op V) a)) })
    (fun _ _ ↦ hom_section_ext fun _ _ _ ↦ rfl)

theorem homAt_moduleHomMap (f : N' ⟶ N) (g : P ⟶ P') (u : onOpen (moduleHom N P) U) (h : V ≤ U)
    (a : onOpen N' V) :
    homAt (show onOpen (moduleHom N' P') U from (moduleHomMap f g).val.app (op U) u) h a =
      g.val.app (op V) (homAt u h (f.val.app (op V) a)) := rfl

variable (N P) in
theorem moduleHomMap_id : moduleHomMap (𝟙 N) (𝟙 P) = 𝟙 (moduleHom N P) := by
  ext U u
  exact hom_section_ext fun _ _ _ ↦ rfl

theorem moduleHomMap_comp (f : N' ⟶ N) (f' : N'' ⟶ N') (g : P ⟶ P') (g' : P' ⟶ P'') :
    moduleHomMap (f' ≫ f) (g ≫ g') = moduleHomMap f g ≫ moduleHomMap f' g' := by
  ext U u
  exact hom_section_ext fun _ _ _ ↦ rfl

/-- Isomorphisms of the source and of the target. -/
def moduleHomIso (f : N ≅ N') (g : P ≅ P') : moduleHom N P ≅ moduleHom N' P' where
  hom := moduleHomMap f.inv g.hom
  inv := moduleHomMap f.hom g.inv
  hom_inv_id := by rw [← moduleHomMap_comp,f.hom_inv_id,g.hom_inv_id,moduleHomMap_id]
  inv_hom_id := by rw [← moduleHomMap_comp,f.inv_hom_id,g.inv_hom_id,moduleHomMap_id]

variable (N P) in
/-- Evaluation of a homomorphism on a section. -/
def moduleHomEval : moduleTensor N (moduleHom N P) ⟶ P :=
  SectionBilinear.lift
    { map := fun U ↦ LinearMap.mk₂ (HolomorphicFunction E U)
        (fun (a : onOpen N U) (u : onOpen (moduleHom N P) U) ↦ homAt u le_rfl a)
        (fun a b u ↦ map_add (homAt u le_rfl) a b) (fun r a u ↦ map_smul (homAt u le_rfl) r a)
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      restrict_map := fun h a u ↦ restrict_homAt u le_rfl h a }

theorem moduleHomEval_sectionTensor (a : onOpen N U) (u : onOpen (moduleHom N P) U) :
    (moduleHomEval N P).val.app (op U) (sectionTensor a u) = homAt u le_rfl a :=
  SectionBilinear.lift_sectionTensor _ a u

/-- A section of `P` times a linear form on `N`. -/
def rankOneHom (b : onOpen P U) (u : onOpen (moduleDual N) U) : onOpen (moduleHom N P) U :=
  homSection
    (fun V h ↦ LinearMap.smulRight (dualAt u h) (restrict P h b))
    (fun {V W} h k a ↦ by
      have hu := restrict_dualAt u h k a
      refine ((restrict P k).map_smulₛₗ (dualAt u h a) _).trans ?_
      rw [restrict_restrict]
      exact congrArg (fun r : HolomorphicFunction E W ↦ r • restrict P (k.trans h) b) hu)

theorem homAt_rankOneHom (b : onOpen P U) (u : onOpen (moduleDual N) U) (h : V ≤ U)
    (a : onOpen N V) : homAt (rankOneHom b u) h a = dualAt u h a • restrict P h b := rfl

theorem restrict_rankOneHom (h : V ≤ U) (b : onOpen P U) (u : onOpen (moduleDual N) U) :
    restrict (moduleHom N P) h (rankOneHom b u) =
      rankOneHom (restrict P h b) (restrict (moduleDual N) h u) :=
  hom_section_ext fun W k a ↦ congrArg
    (fun c : onOpen P W ↦ dualAt u (k.trans h) a • c)
      (restrict_restrict P k h b).symm

variable (N P) in
/-- The map `P ⊗ N^∨ → Hom(N,P)`. -/
def tensorDualToHom : moduleTensor P (moduleDual N) ⟶ moduleHom N P :=
  SectionBilinear.lift
    { map := fun U ↦ LinearMap.mk₂ (HolomorphicFunction E U)
        (fun (b : onOpen P U) (u : onOpen (moduleDual N) U) ↦ rankOneHom b u)
        (fun b c u ↦ hom_section_ext fun V h a ↦ by
          rw [homAt_add,homAt_rankOneHom,homAt_rankOneHom,homAt_rankOneHom,map_add,smul_add])
        (fun r b u ↦ hom_section_ext fun V h a ↦ by
          rw [homAt_smul,homAt_rankOneHom,homAt_rankOneHom,(restrict P h).map_smulₛₗ]
          exact smul_comm _ _ _)
        (fun b u v ↦ hom_section_ext fun V h a ↦ add_smul _ _ _)
        (fun r b u ↦ hom_section_ext fun V h a ↦ mul_smul _ _ _)
      restrict_map := fun h b u ↦ restrict_rankOneHom h b u }

theorem tensorDualToHom_sectionTensor (b : onOpen P U) (u : onOpen (moduleDual N) U) :
    (tensorDualToHom N P).val.app (op U) (sectionTensor b u) = rankOneHom b u :=
  SectionBilinear.lift_sectionTensor _ b u

end ComplexGeometry
