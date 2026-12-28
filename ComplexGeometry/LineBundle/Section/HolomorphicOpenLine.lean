module

public import ComplexGeometry.Sheaf.Open.Structure.Basic
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Restriction of the sheaf of a line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] {ι : Type*} (L : LineCocycle E X ι) (U : Opens X)

def lineSections (V : Opens U) :
    L.sectionsOn (up U V) ≃ₗ[ℂ] (L.restrict U).sectionsOn V where
  toFun := (L.restrict (up U V)).pullbackSections (upEquiv E U V).contMDiff
  invFun := ((L.restrict U).restrict V).pullbackSections (upEquiv E U V).symm.contMDiff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lineIso : (functor E U).obj L.moduleSheaf ≅ (L.restrict U).moduleSheaf where
  hom := ⟨{
    app := fun V ↦ ModuleCat.ofHom
      (X := Sec ((functor E U).obj L.moduleSheaf) V.unop)
      (Y := Sec (L.restrict U).moduleSheaf V.unop)
      { toFun := lineSections L U V.unop
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    naturality := by intros; rfl }⟩
  inv := ⟨{
    app := fun V ↦ ModuleCat.ofHom
      (X := Sec (L.restrict U).moduleSheaf V.unop)
      (Y := Sec ((functor E U).obj L.moduleSheaf) V.unop)
      { toFun := (lineSections L U V.unop).symm
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    naturality := by intros; rfl }⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem lineIso_hom_apply (V : Opens U) (s : L.sectionsOn (up U V)) (x : V) :
    (show (L.restrict U).sectionsOn V from action (lineIso L U).hom V s).val x =
      s.val (upEquiv E U V x) := rfl

theorem lineIso_inv_apply (V : Opens U) (s : (L.restrict U).sectionsOn V) (x : up U V) :
    (show L.sectionsOn (up U V) from action (lineIso L U).inv V s).val x =
      s.val ((upEquiv E U V).symm x) := rfl

end HolomorphicOpen

end ComplexGeometry
