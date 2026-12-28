module

public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeClass

/-!
# The degree-one edge map to the first higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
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

/-- The edge homomorphism to sections of the first right derived pushforward. -/
def edge : (under M).H 1 →+ Sec (((direct σ).rightDerived 1).obj M) ⊤ :=
  (action (Cech.iso σ J 1).inv ⊤).toAddMonoidHom.comp (edgeClass σ J)

theorem edge_toResolution (x : (under M).H 1) :
    action (Cech.iso σ J 1).hom ⊤ (edge σ J x) = edgeClass σ J x := by
  change action (Cech.iso σ J 1).hom ⊤
    (action (Cech.iso σ J 1).inv ⊤ (edgeClass σ J x)) = _
  rw [action_comp, (Cech.iso σ J 1).inv_hom_id]
  rfl

theorem edge_smul (s : Coeff S ⊤) (x : (under M).H 1) :
    edge σ J (Sheaf.H.map (mult M (pull σ ⊤ s)) 1 x) = s • edge σ J x := by
  change action (Cech.iso σ J 1).inv ⊤
      (edgeClass σ J (Sheaf.H.map (mult M (pull σ ⊤ s)) 1 x)) = _
  rw [edgeClass_smul, map_smul]
  rfl

theorem edge_connecting (x : Sec (syz J 1) ⊤) :
    action (Cech.iso σ J 1).hom ⊤ (edge σ J (connecting J x)) = pointClass σ J 1 x := by
  rw [edge_toResolution, edgeClass_connecting]

end DirectImage

end ComplexGeometry
