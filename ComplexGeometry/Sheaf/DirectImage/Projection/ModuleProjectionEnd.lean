module

import ComplexGeometry.Sheaf.DirectImage.Projection.FirstProjectionEnd
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstComparison
public import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjection

/-!
# Endomorphisms under comparison with the first derived image of additive sheaves
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

namespace DirectImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : A ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

variable (K : InjectiveResolution (under M))

theorem epi_additive_moduleProjection :
    Epi ((SheafOfModules.toSheaf A).map (moduleProjection σ J)) := by
  let : Epi ((SheafOfModules.toSheaf A).map (Cech.π σ J 1)) := additive_quotient_epi σ J
  change Epi ((SheafOfModules.toSheaf A).map (Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv))
  rw [Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem moduleFirstComparison_end (u : additiveRow J ⟶ additiveRow J)
    (f : under (((direct σ).rightDerived 1).obj M) ⟶ under (((direct σ).rightDerived 1).obj M))
    (hf : (BaseMap.push (TopCat.ofHom p)).map u.τ₃ ≫
        (SheafOfModules.toSheaf A).map (moduleProjection σ J) =
      (SheafOfModules.toSheaf A).map (moduleProjection σ J) ≫ f) :
    f ≫ (moduleFirstComparison σ J K).hom = (moduleFirstComparison σ J K).hom ≫
      ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map u.τ₁ := by
  let : Epi ((SheafOfModules.toSheaf A).map (moduleProjection σ J)) := epi_additive_moduleProjection σ J
  apply (cancel_epi ((SheafOfModules.toSheaf A).map (moduleProjection σ J))).1
  rw [← Category.assoc, ← hf, Category.assoc]
  change (BaseMap.push (TopCat.ofHom p)).map u.τ₃ ≫
      ((SheafOfModules.toSheaf A).map (Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv) ≫
        (moduleFirstComparison σ J K).hom) = _
  rw [moduleFirstComparison_π]
  conv_rhs =>
    rw [← Category.assoc]
    change ((SheafOfModules.toSheaf A).map (Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv) ≫
      (moduleFirstComparison σ J K).hom) ≫ _
    rw [moduleFirstComparison_π]
  exact firstProjection_postcompose K
    (firstComparison (under_exact (row_exact J 0)) K (𝟙 _))
    (BaseMap.push (TopCat.ofHom p)) (under_exact (row_exact J 0)) u u.τ₁ (by
      rw [firstComparison_τ₁, Category.comp_id, Category.id_comp])

end DirectImage

end ComplexGeometry
