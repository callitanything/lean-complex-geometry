module

public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections
import ComplexGeometry.Sheaf.DirectImage.Projection.ProjectionComparison
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong

/-!
# Evaluation of coefficient sections represented over the same tube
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

set_option backward.isDefEq.respectTransparency false

variable (K : InjectiveResolution (under M))

variable {P : Type} [AddCommGroup P] (a : GX (TopCat.of X) P ⟶ under M)
  (I : InjectiveResolution (GX (TopCat.of X) P)) {D V : Opens Y}

variable {b : Y} {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) (hi : ∀ z, p (i z) = b)
  {H : TopCat.Sheaf AddCommGrpCat.{0} Z} (d : under M ⟶ (BaseMap.push i).obj H)
  (k : GX Z P ⟶ H) (hk : a ≫ d = BaseMap.constant i P ≫ (BaseMap.push i).map k)

include hk

theorem coefficientSections_class (hb : b ∈ D)
    (s : S (firstCycles I).obj (Opens.comap p D)) (t : Sec (push σ (syz J 1)) D)
    (he : coefficientSections σ J K a D (project p I D s) = action (moduleProjection σ J) D t) :
    boundaryAlong σ J i hi d hb t =
      Sheaf.H.map k 1 (constantAlong I i (top_le_tube p i hi hb) s) := by
  have hc := classAlong_compare p (firstSyzygyRow_shortExact I)
    (under_exact (row_exact J 0)) K (resolutionComparison I K a)
    (firstComparison (under_exact (row_exact J 0)) K (𝟙 _)) i hi
    (BaseMap.constant i P) d k hk hb s t
    (coefficientSections_project σ J K a I s t he)
  rw [firstComparison_τ₁, Category.id_comp] at hc
  exact hc

end DirectImage

end ComplexGeometry
