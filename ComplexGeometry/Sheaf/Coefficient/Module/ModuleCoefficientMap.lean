module

public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstComparison
import ComplexGeometry.Sheaf.DirectImage.Projection.FirstProjectionNatural
public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionComparison

/-!
# The additive map to the first higher direct image of a module
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : S ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

variable (K : InjectiveResolution (under M))

variable {U : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
  (a : U ⟶ under M)

/-- Apply the derived pushforward to a coefficient morphism and use the
resolution comparison to return to module cohomology. -/
def moduleFirstMap :
    ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).obj U ⟶
      under (((direct σ).rightDerived 1).obj M) :=
  ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map a ≫
    (moduleFirstComparison σ J K).inv

theorem moduleFirstMap_comparison :
    moduleFirstMap σ J K a ≫ (moduleFirstComparison σ J K).hom =
      ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map a := by
  simp only [moduleFirstMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem moduleFirstMap_projection (I : InjectiveResolution U) :
    firstProjection I (BaseMap.push (TopCat.ofHom p)) ≫ moduleFirstMap σ J K a ≫
      (moduleFirstComparison σ J K).hom =
        (BaseMap.push (TopCat.ofHom p)).map (resolutionComparison I K a).τ₃ ≫
          firstProjection K (BaseMap.push (TopCat.ofHom p)) := by
  rw [moduleFirstMap_comparison, firstProjection_natural]

theorem moduleFirstMap_id :
    moduleFirstMap σ J K (𝟙 (under M)) = (moduleFirstComparison σ J K).inv := by
  dsimp only [moduleFirstMap]
  rw [((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map_id, Category.id_comp]

end DirectImage

end ComplexGeometry
