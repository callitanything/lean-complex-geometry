module

import ComplexGeometry.Fibration.Tube.Integral.TubeClassComparison
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong

/-!
# Equality after change of coefficients on every map into a smaller tube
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
theorem exists_tube_coefficientClass (hb : b ∈ D)
    (s : S (firstCycles I).obj (Opens.comap p D))
    (t : S (firstCycles L).obj (Opens.comap p D))
    (he : coefficientSections σ J K a D (project p I D s) =
      coefficientSections σ J K d D (project p L D t)) :
    ∃ V : Opens Y, V ≤ D ∧ b ∈ V ∧
      ∀ {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) (_ : ⊤ ≤ BaseMap.pre i (Opens.comap p V))
        {G : TopCat.Sheaf AddCommGrpCat.{0} Z} (r : under M ⟶ (BaseMap.push i).obj G)
        (w : ⊤ ≤ BaseMap.pre i (Opens.comap p D)),
        classAlong i (firstSyzygyRow_shortExact I) (a ≫ r) w s =
          classAlong i (firstSyzygyRow_shortExact L) (d ≫ r) w t := by
  have hI := congrArg (fun k ↦ k.hom.app (op D) s)
    (moduleFirstMap_projection σ J K a I)
  have hL := congrArg (fun k ↦ k.hom.app (op D) t)
    (moduleFirstMap_projection σ J K d L)
  change (moduleFirstComparison σ J K).hom.hom.app (op D)
    (coefficientSections σ J K a D (project p I D s)) = _ at hI
  change (moduleFirstComparison σ J K).hom.hom.app (op D)
    (coefficientSections σ J K d D (project p L D t)) = _ at hL
  have eqn := hI.symm.trans ((congrArg ((moduleFirstComparison σ J K).hom.hom.app (op D)) he).trans hL)
  exact exists_tube_classAlong_compare p (firstSyzygyRow_shortExact I)
    (firstSyzygyRow_shortExact L) K (resolutionComparison I K a) (resolutionComparison L K d)
    hb s t eqn

end DirectImage

end ComplexGeometry
