module

public import ComplexGeometry.Sheaf.DirectImage.Local.SyzygyEvaluation
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdge

/-!
# Values of the first higher direct image along maps into fibers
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
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {b : Y} (hi : ∀ z, f (i z) = b)
  {G : TopCat.Sheaf AddCommGrpCat.{0} Z} (a : under M ⟶ (BaseMap.push i).obj G)
  {D V : Opens Y}

/-- Evaluate a germ of the first higher direct image along a map into the fiber. -/
def evaluation : GermEvaluation (((direct σ).rightDerived 1).obj M) b (G.H 1) where
  app := fun {D} h ↦ ((resolutionEvaluation σ J i hi a).app h).comp
    (action (Cech.iso σ J 1).hom D).toAddMonoidHom
  res := by
    intro D V i' hv x
    change (resolutionEvaluation σ J i hi a).app hv
      (action (Cech.iso σ J 1).hom V (rst _ i' x)) = _
    rw [action_res]
    exact (resolutionEvaluation σ J i hi a).res i' hv _

/-- The edge section evaluates to the pullback of the original class. -/
theorem evaluation_edge (x : (under M).H 1) :
    (evaluation σ J i hi a).app (D := ⊤) trivial (edge σ J x) =
      BaseMap.pullSheaf i a 1 x := by
  change (resolutionEvaluation σ J i hi a).app (D := ⊤) trivial
    (action (Cech.iso σ J 1).hom ⊤ (edge σ J x)) = _
  rw [edge_toResolution]
  exact resolutionEvaluation_edgeClass σ J i hi a x

/-- The same comparison holds on every neighborhood of the chosen point. -/
theorem evaluation_edge_res (h : b ∈ D) (x : (under M).H 1) :
    (evaluation σ J i hi a).app h (rst _ le_top (edge σ J x)) =
      BaseMap.pullSheaf i a 1 x := by
  rw [(evaluation σ J i hi a).res le_top h, evaluation_edge]

end DirectImage

end ComplexGeometry
