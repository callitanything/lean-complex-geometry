module

public import ComplexGeometry.Sheaf.Open.Structure.Basic

/-!
# Restriction of the structure module
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)
local notation "OU" => SheafOfModules.unit (holomorphicStructureSheaf E U)

def unitIso : (functor E U).obj OX ≅ OU where
  hom := ⟨{
    app := fun V ↦ ModuleCat.ofHom (X := Sec ((functor E U).obj OX) V.unop) (Y := Sec OU V.unop)
      { toFun := (structureIso E U).inv.hom.app V
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    naturality := by intros; rfl }⟩
  inv := ⟨{
    app := fun V ↦ ModuleCat.ofHom (X := Sec OU V.unop) (Y := Sec ((functor E U).obj OX) V.unop)
      { toFun := (structureIso E U).hom.hom.app V
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    naturality := by intros; rfl }⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem unitIso_hom_apply (V : Opens U) (g : HolomorphicFunction E (up U V)) (x : V) :
    (show HolomorphicFunction E V from action (unitIso E U).hom V g) x =
      g (upEquiv E U V x) := rfl

theorem unitIso_inv_apply (V : Opens U) (g : HolomorphicFunction E V) (x : up U V) :
    (show HolomorphicFunction E (up U V) from action (unitIso E U).inv V g) x =
      g ((upEquiv E U V).symm x) := rfl

end HolomorphicOpen

end ComplexGeometry
