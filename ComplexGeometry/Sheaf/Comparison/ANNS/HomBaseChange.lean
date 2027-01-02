module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterII.InternalHomProjective
public import ComplexGeometry.Sheaf.Module.Hom.Basic

/-!
# Homomorphisms and the change of the structure sheaf

The isomorphism between the two sheaves of holomorphic functions identifies
the homomorphisms of the core with the internal homomorphisms used in the
comparison. Values on sections do not change.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite HolomorphicModule

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N P : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Homomorphisms of the modules after the change of the structure sheaf. -/
abbrev changedHom : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
  InternalHom.homSheaf (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e N) (changeBase E M e P)

variable {N P} in
/-- The same family of maps, linear for the changed scalars. -/
def homToChanged {U : Opens M} (u : onOpen (moduleHom N P) U) :
    InternalHom.sections (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N) (changeBase E M e P) U :=
  ⟨fun i ↦
    { toFun := fun a ↦ homAt u i.property (show onOpen N i.val from a)
      map_add' := fun a b ↦ map_add (homAt u i.property) (show onOpen N i.val from a) b
      map_smul' := fun r a ↦ map_smul (homAt u i.property) (functionsEquiv E M e i.val r)
        (show onOpen N i.val from a) },
    fun i j a ↦ restrict_homAt u i j a⟩

variable {N P} in
theorem changed_smul {V : Opens M} (r : HolomorphicFunction E V)
    (f : ANNS.ChapterII.Ringed.Descent.Frame.sec
        (X := InternalHom.space (coordinateAtlas E M e).functions) (changeBase E M e N) V →ₗ[
          ANNS.ChapterII.Ringed.Descent.R (InternalHom.space (coordinateAtlas E M e).functions) V]
      ANNS.ChapterII.Ringed.Descent.Frame.sec
        (X := InternalHom.space (coordinateAtlas E M e).functions) (changeBase E M e P) V)
    (a : onOpen N V) :
    (show onOpen P V from f (show onOpen N V from r • a)) = r • (show onOpen P V from f a) := by
  let k : ANNS.ChapterII.Ringed.Descent.R (InternalHom.space (coordinateAtlas E M e).functions) V :=
    (functionsEquiv E M e V).symm r
  have hk : functionsEquiv E M e V k = r := RingEquiv.apply_symm_apply _ r
  have h : (show onOpen P V from f (show onOpen N V from functionsEquiv E M e V k • a)) =
      functionsEquiv E M e V k • (show onOpen P V from f a) := f.map_smul k a
  rwa [hk] at h

variable {N P} in
theorem bijective_homToChanged (U : Opens M) :
    Function.Bijective (homToChanged E M e (N := N) (P := P) (U := U)) := by
  constructor
  · intro u v h
    apply hom_section_ext
    intro V i a
    exact congrArg (fun w : InternalHom.sections
      (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N) (changeBase E M e P) U ↦ InternalHom.atOpen w i a) h
  · intro v
    refine ⟨homSection
      (fun V h ↦
        { toFun := fun a ↦ InternalHom.atOpen v h a
          map_add' := fun a b ↦ map_add (InternalHom.atOpen v h) a b
          map_smul' := fun r a ↦ changed_smul E M e r (InternalHom.atOpen v h) a })
      (fun h k a ↦ InternalHom.natural v h k a),?_⟩
    exact InternalHom.ext fun _ _ ↦ rfl

/-- The comparison on sections, linear for the changed scalars. -/
def homChange (U : Opens M) : (changeBase E M e (moduleHom N P)).val.obj (op U) →ₗ[
    (coordinateAtlas E M e).scalarSheaf.obj.obj (op U)] (changedHom E M e N P).val.obj (op U) where
  toFun u := homToChanged E M e (show onOpen (moduleHom N P) U from u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Changing the structure sheaf commutes with homomorphisms. -/
def baseChangeHomIso : changeBase E M e (moduleHom N P) ≅ changedHom E M e N P :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (LinearEquiv.ofBijective (homChange E M e N P U.unop)
        (bijective_homToChanged E M e U.unop)).toModuleIso)
      (by intro A B j; ext; rfl))

theorem baseChangeHomIso_hom_app (U : Opens M) (u : onOpen (moduleHom N P) U) :
    (baseChangeHomIso E M e N P).hom.val.app (op U)
      (show (changeBase E M e (moduleHom N P)).val.obj (op U) from u) = homToChanged E M e u := by
  change (((SheafOfModules.forget _).map (baseChangeHomIso E M e N P).hom).app (op U))
    (show (changeBase E M e (moduleHom N P)).val.obj (op U) from u) = _
  simp only [baseChangeHomIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- The two unit modules, with equal values of functions. -/
def unitChangeIso : InternalHom.scalars (InternalHom.space (coordinateAtlas E M e).functions) ≅
    changeBase E M e (unitModule E M) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ LinearEquiv.toModuleIso
        (show (InternalHom.scalars
            (InternalHom.space (coordinateAtlas E M e).functions)).val.obj U ≃ₗ[
              (coordinateAtlas E M e).scalarSheaf.obj.obj U]
            (changeBase E M e (unitModule E M)).val.obj U from
          { toFun := fun f ↦ functionsEquiv E M e U.unop f
            invFun := fun f ↦ (functionsEquiv E M e U.unop).symm f
            left_inv := (functionsEquiv E M e U.unop).symm_apply_apply
            right_inv := (functionsEquiv E M e U.unop).apply_symm_apply
            map_add' := map_add (functionsEquiv E M e U.unop)
            map_smul' := map_mul (functionsEquiv E M e U.unop) }))
      (by intro A B j; ext; rfl))

/-- The dual of the core is the dual used in the comparison. -/
def baseChangeDualIso : InternalHom.dual (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e N) ≅ changeBase E M e (moduleDual N) :=
  (InternalHom.functor (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e N)).mapIso (unitChangeIso E M e) ≪≫
      (baseChangeHomIso E M e N (unitModule E M)).symm

theorem unitChangeIso_hom_app (U : Opens M)
    (f : (InternalHom.scalars (InternalHom.space (coordinateAtlas E M e).functions)).val.obj (op U)) :
    (unitChangeIso E M e).hom.val.app (op U) f = functionsEquiv E M e U f := by
  change (((SheafOfModules.forget _).map (unitChangeIso E M e).hom).app (op U)) f = _
  simp only [unitChangeIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- A linear form keeps its values under the comparison. -/
theorem dualAt_baseChangeDualIso {U V : Opens M}
    (f : (InternalHom.dual (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N)).val.obj (op U)) (h : V ≤ U) (a : onOpen N V) :
    dualAt (N := N)
      (show onOpen (moduleDual N) U from (baseChangeDualIso E M e N).hom.val.app (op U) f) h a =
        functionsEquiv E M e V (InternalHom.eval
          (X := InternalHom.space (coordinateAtlas E M e).functions) f h a) := by
  let H := baseChangeHomIso E M e N (unitModule E M)
  let g : (changedHom E M e N (unitModule E M)).val.obj (op U) :=
    ((InternalHom.functor (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N)).map (unitChangeIso E M e).hom).val.app (op U) f
  have hi : H.hom.val.app (op U) (H.inv.val.app (op U) g) = g :=
    congrArg (fun k : changedHom E M e N (unitModule E M) ⟶ changedHom E M e N (unitModule E M) ↦
      (k.val.app (op U)).hom g) H.inv_hom_id
  have hh := (baseChangeHomIso_hom_app E M e N (unitModule E M) U (H.inv.val.app (op U) g)).symm.trans hi
  have hv := congrArg (fun w : InternalHom.sections
    (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e N) (changeBase E M e (unitModule E M)) U ↦ InternalHom.atOpen w h a) hh
  exact hv.trans (unitChangeIso_hom_app E M e V _)

end ComplexGeometry.ANNSComparison
