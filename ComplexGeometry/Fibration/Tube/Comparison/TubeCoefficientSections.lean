module

import ComplexGeometry.Fibration.Tube.Comparison.TubeCoefficientClass
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlongMap
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections

/-!
# Changing the coefficients of classes on a tube after shrinking the base
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.Comparison.Along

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

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
  (a : GX (TopCat.of X) P ⟶ under M) (d : GX (TopCat.of X) Q ⟶ under M)
  (I : InjectiveResolution (GX (TopCat.of X) P))
  (L : InjectiveResolution (GX (TopCat.of X) Q)) {D : Opens Y} {b : Y}

set_option backward.isDefEq.respectTransparency false in
theorem exists_tube_coefficientSections [T2Space X] [ParacompactSpace ↥(Opens.comap p D)]
    (hb : b ∈ D) (x : Hs (GX (TopCat.of (Opens.comap p D)) P) 1)
    (y : Hs (GX (TopCat.of (Opens.comap p D)) Q) 1)
    (he : coefficientSections σ J K a D (constantTubeEdge p I D x) =
      coefficientSections σ J K d D (constantTubeEdge p L D y)) :
    ∃ V : Opens Y, V ≤ D ∧ b ∈ V ∧
      ∀ {Z : TopCat.{0}} (j : Z ⟶ TopCat.of (Opens.comap p D))
        (_ : ∀ z, p (j z).val ∈ V),
        let i := j ≫ Trace.incl (X := TopCat.of X) (Opens.comap p D : Set X)
        ∀ {G : TopCat.Sheaf AddCommGrpCat.{0} Z}
        (r : under M ⟶ (BaseMap.push i).obj G)
        (g : GX Z P ⟶ G) (k : GX Z Q ⟶ G)
        (_ : a ≫ r = BaseMap.constant i P ≫
          (BaseMap.push i).map g)
        (_ : d ≫ r = BaseMap.constant i Q ≫
          (BaseMap.push i).map k),
        Sheaf.H.map g 1 (BaseMap.pullConstant j P 1 x) =
          Sheaf.H.map k 1 (BaseMap.pullConstant j Q 1 y) := by
  obtain ⟨s, rfl⟩ := surjective_openClass I (Opens.comap p D) x
  obtain ⟨t, rfl⟩ := surjective_openClass L (Opens.comap p D) y
  rw [constantTubeEdge_openClass, constantTubeEdge_openClass] at he
  obtain ⟨V, hVD, hbV, hV⟩ := exists_tube_coefficientClass σ J K a d I L hb s t he
  refine ⟨V, hVD, hbV, ?_⟩
  intro Z j hj i G r g k hg hk
  have wi : ⊤ ≤ BaseMap.pre i (Opens.comap p V) := by
    intro z _
    exact hj z
  have w : ⊤ ≤ BaseMap.pre i (Opens.comap p D) := by
    intro z _
    exact (j z).property
  have hcomp := hV i wi r w
  rw [hg, hk, classAlong_constant_map, classAlong_constant_map] at hcomp
  have hx := pullConstant_openClass I j s
  have hy := pullConstant_openClass L j t
  change BaseMap.pullConstant j P 1 (openClass I (Opens.comap p D) s) =
    constantAlong I i w s at hx
  change BaseMap.pullConstant j Q 1 (openClass L (Opens.comap p D) t) =
    constantAlong L i w t at hy
  rw [hx, hy]
  exact hcomp

end DirectImage

end ComplexGeometry
