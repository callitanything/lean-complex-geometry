module

public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstQuotient
public import ComplexGeometry.Sheaf.Cohomology.FlasqueQuotientIso
public import Oka.CechDirectImage

/-!
# Forgetting the module structure on a first higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : S ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

variable (K : InjectiveResolution (under M))

def moduleFirstComparison :
    under (((direct σ).rightDerived 1).obj M) ≅
      ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).obj (under M) :=
  (SheafOfModules.toSheaf S).mapIso (Cech.iso σ J 1) ≪≫
    (moduleFirstQuotient σ J).derivedIso (under_exact (row_exact J 0)) K
      (Oka.Grauert.flasque (term J 0))

set_option backward.isDefEq.respectTransparency false in
theorem moduleFirstComparison_π :
    (SheafOfModules.toSheaf S).map (Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv) ≫
      (moduleFirstComparison σ J K).hom =
    (BaseMap.push (TopCat.ofHom p)).map
        (firstComparison (under_exact (row_exact J 0)) K (𝟙 _)).τ₃ ≫
      firstProjection K (BaseMap.push (TopCat.ofHom p)) := by
  rw [Functor.map_comp]
  change (SheafOfModules.toSheaf S).map (Cech.π σ J 1) ≫
      (SheafOfModules.toSheaf S).map (Cech.iso σ J 1).inv ≫
        ((SheafOfModules.toSheaf S).mapIso (Cech.iso σ J 1)).hom ≫
          ((moduleFirstQuotient σ J).derivedIso (under_exact (row_exact J 0)) K
            (Oka.Grauert.flasque (term J 0))).hom = _
  have hi : (SheafOfModules.toSheaf S).map (Cech.iso σ J 1).inv ≫
      ((SheafOfModules.toSheaf S).mapIso (Cech.iso σ J 1)).hom = 𝟙 _ :=
    ((SheafOfModules.toSheaf S).mapIso (Cech.iso σ J 1)).inv_hom_id
  rw [← Category.assoc ((SheafOfModules.toSheaf S).map (Cech.iso σ J 1).inv), hi,
    Category.id_comp]
  exact (moduleFirstQuotient σ J).π_derivedIso_hom (under_exact (row_exact J 0)) K
    (Oka.Grauert.flasque (term J 0))

end DirectImage

end ComplexGeometry
