module

import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjectionEnd
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections

/-!
# Changing coefficients by an endomorphism of the module resolution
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

variable (u : additiveRow J ⟶ additiveRow J)
  (f : under (((direct σ).rightDerived 1).obj M) ⟶ under (((direct σ).rightDerived 1).obj M))
  (hf : (BaseMap.push (TopCat.ofHom p)).map u.τ₃ ≫
      (SheafOfModules.toSheaf A).map (moduleProjection σ J) =
    (SheafOfModules.toSheaf A).map (moduleProjection σ J) ≫ f)

include hf

set_option backward.isDefEq.respectTransparency false in
theorem moduleFirstMap_end {U : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
    (a : U ⟶ under M) :
    moduleFirstMap σ J K (a ≫ u.τ₁) = moduleFirstMap σ J K a ≫ f := by
  apply (cancel_mono (moduleFirstComparison σ J K).hom).1
  rw [moduleFirstMap_comparison, Category.assoc,
    moduleFirstComparison_end σ J K u f hf, Functor.map_comp]
  rw [← Category.assoc, moduleFirstMap_comparison σ J K a]

theorem coefficientSections_end {P : Type} [AddCommGroup P]
    (a : GX (TopCat.of X) P ⟶ under M) (D : Opens Y)
    (s : S (constantImage p P 1).obj D) :
    coefficientSections σ J K (a ≫ u.τ₁) D s =
      f.hom.app (op D) (coefficientSections σ J K a D s) := by
  have h := congrArg (fun k ↦ k.hom.app (op D) s)
    (moduleFirstMap_end σ J K u f hf a)
  exact h

end DirectImage

end ComplexGeometry
