module

public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstQuotient
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeValue

/-!
# Local representatives in the module resolution
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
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

attribute [local instance] push_leftExact push_additive

variable {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {b : Y} (hi : ∀ z, p (i z) = b)
  {G : TopCat.Sheaf AddCommGrpCat.{0} Z} (d : under M ⟶ (BaseMap.push i).obj G)
  {D : Opens Y}

abbrev moduleProjection :
    push σ (syz J 1) ⟶ ((direct σ).rightDerived 1).obj M :=
  Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv

theorem exists_local_moduleProjection (hb : b ∈ D)
    (s : Sec (((direct σ).rightDerived 1).obj M) D) :
    ∃ (V : Opens Y) (e : V ≤ D), b ∈ V ∧
      ∃ t : Sec (push σ (syz J 1)) V, action (moduleProjection σ J) V t = rst _ e s := by
  let : Epi (Cech.π σ J 1) := classProjection_epi σ J
  let : Epi (moduleProjection σ J) := by
    unfold moduleProjection
    infer_instance
  exact epi_lifts (moduleProjection σ J) inferInstance D s b hb

theorem evaluation_moduleProjection (hb : b ∈ D) (s : Sec (push σ (syz J 1)) D) :
    (evaluation σ J i hi d).app hb (action (moduleProjection σ J) D s) =
      boundaryAlong σ J i hi d hb s := by
  change (resolutionEvaluation σ J i hi d).app hb
    (action (Cech.iso σ J 1).hom D (action (moduleProjection σ J) D s)) = _
  rw [action_comp]
  change (resolutionEvaluation σ J i hi d).app hb
    (action ((Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv) ≫ (Cech.iso σ J 1).hom) D s) = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact resolutionEvaluation_action σ J i hi d hb s

end DirectImage

end ComplexGeometry
