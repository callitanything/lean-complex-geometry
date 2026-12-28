module

public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientMap
public import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjection
public import ComplexGeometry.Sheaf.DirectImage.Projection.ProjectionSections

/-!
# Changing coefficients on local sections of the first higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : A ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

variable (K : InjectiveResolution (under M))

variable {P : Type} [AddCommGroup P] (a : GX (TopCat.of X) P ⟶ under M)
  (I : InjectiveResolution (GX (TopCat.of X) P)) {D V : Opens Y}

abbrev coefficientSections (U : Opens Y) :
    S (constantImage p P 1).obj U →+ Sec (((direct σ).rightDerived 1).obj M) U :=
  ((moduleFirstMap σ J K a).hom.app (op U)).hom

theorem coefficientSections_res (e : V ≤ D) (s : S (constantImage p P 1).obj D) :
    coefficientSections σ J K a V (res _ e s) =
      rst _ e (coefficientSections σ J K a D s) := by
  change (moduleFirstMap σ J K a).hom.app (op V)
      ((constantImage p P 1).obj.map (homOfLE e).op s) =
    (under (((direct σ).rightDerived 1).obj M)).obj.map (homOfLE e).op
      ((moduleFirstMap σ J K a).hom.app (op D) s)
  exact ConcreteCategory.congr_hom ((moduleFirstMap σ J K a).hom.naturality (homOfLE e).op) s

theorem coefficientSections_project
    (s : S (firstCycles I).obj (Opens.comap p D)) (t : Sec (push σ (syz J 1)) D)
    (he : coefficientSections σ J K a D (project p I D s) = action (moduleProjection σ J) D t) :
    ((BaseMap.push (TopCat.ofHom p)).map (resolutionComparison I K a).τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s =
      ((BaseMap.push (TopCat.ofHom p)).map
          (firstComparison (under_exact (row_exact J 0)) K (𝟙 _)).τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) t := by
  have hI := congrArg (fun k ↦ k.hom.app (op D) s)
    (moduleFirstMap_projection σ J K a I)
  have hJ := congrArg (fun k ↦ k.hom.app (op D) t)
    (moduleFirstComparison_π σ J K)
  change (moduleFirstComparison σ J K).hom.hom.app (op D)
    (coefficientSections σ J K a D (project p I D s)) = _ at hI
  change (moduleFirstComparison σ J K).hom.hom.app (op D)
    (action (moduleProjection σ J) D t) = _ at hJ
  exact hI.symm.trans ((congrArg ((moduleFirstComparison σ J K).hom.hom.app (op D)) he).trans hJ)

end DirectImage

end ComplexGeometry
