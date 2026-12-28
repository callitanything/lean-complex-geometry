module

public import Oka.OpenDirect

/-!
# Comparison maps for injective resolutions restricted to open sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {L M N : SheafOfModules.{0} A}

open HomologicalComplex

variable (D : Opens X)

theorem resolution_ι_zero (I : InjectiveResolution L) :
    (resolution D I).ι.f 0 = (resF D A).map (I.ι.f 0) := by
  let F := resF D A
  let c := ComplexShape.up ℕ
  change ((singleMapHomologicalComplex F c 0).inv.app L).f 0 ≫
    ((F.mapHomologicalComplex c).map I.ι).f 0 = _
  rw [singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f]
  change 𝟙 (F.obj L) ≫ F.map (𝟙 L) ≫ F.map (I.ι.f 0) = _
  erw [F.map_id, Category.id_comp, Category.id_comp]

theorem resolution_comm (f : L ⟶ M) (I : InjectiveResolution L) (J : InjectiveResolution M)
    (φ : I.cocomplex ⟶ J.cocomplex) (h : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (resolution D I).ι.f 0 ≫ (((resF D A).mapHomologicalComplex _).map φ).f 0 =
      (resF D A).map f ≫ (resolution D J).ι.f 0 := by
  erw [resolution_ι_zero, resolution_ι_zero, Functor.mapHomologicalComplex_map_f,
    ← Functor.map_comp, h, Functor.map_comp]
  rfl

end OpenImage

end ComplexGeometry
