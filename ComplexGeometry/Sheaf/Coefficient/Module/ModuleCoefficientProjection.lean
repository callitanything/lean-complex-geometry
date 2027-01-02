module

import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientClass
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong

/-!
# Evaluation after choosing a local representative for the constant sheaf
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

variable {P : Type} [AddCommGroup P] (a : GX (TopCat.of X) P ⟶ under M)
  (I : InjectiveResolution (GX (TopCat.of X) P)) {D V : Opens Y}

variable {b : Y} {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) (hi : ∀ z, p (i z) = b)
  {H : TopCat.Sheaf AddCommGrpCat.{0} Z} (d : under M ⟶ (BaseMap.push i).obj H)
  (k : GX Z P ⟶ H) (hk : a ≫ d = BaseMap.constant i P ≫ (BaseMap.push i).map k)

include hk

theorem evaluation_coefficientSections_project (hb : b ∈ D)
    (s : S (firstCycles I).obj (Opens.comap p D)) :
    (evaluation σ J i hi d).app hb (coefficientSections σ J K a D (project p I D s)) =
      Sheaf.H.map k 1 (constantAlong I i (top_le_tube p i hi hb) s) := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_local_moduleProjection σ J hb
    (coefficientSections σ J K a D (project p I D s))
  let s' := res _ (show Opens.comap p V ≤ Opens.comap p D from fun _ hx ↦ e hx) s
  have he : coefficientSections σ J K a V (project p I V s') =
      action (moduleProjection σ J) V t := by
    rw [project_res p I e, coefficientSections_res]
    exact ht.symm
  calc
    (evaluation σ J i hi d).app hb (coefficientSections σ J K a D (project p I D s)) =
        (evaluation σ J i hi d).app hv (action (moduleProjection σ J) V t) := by
      rw [ht, (evaluation σ J i hi d).res e hv]
    _ = boundaryAlong σ J i hi d hv t := evaluation_moduleProjection σ J i hi d hv t
    _ = Sheaf.H.map k 1 (constantAlong I i (top_le_tube p i hi hv) s') :=
      coefficientSections_class σ J K a I i hi d k hk hv s' t he
    _ = Sheaf.H.map k 1 (constantAlong I i (top_le_tube p i hi hb) s) := by
      congr 1
      exact constantAlong_res I i (top_le_tube p i hi hv)
        (show Opens.comap p V ≤ Opens.comap p D from fun _ hx ↦ e hx) s

end DirectImage

end ComplexGeometry
