module

public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeClass

/-!
# Restricting first syzygy sections to a fiber
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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

include hi in
theorem image_le_pre (hb : b ∈ D) : ⊤ ≤ BaseMap.pre i (pre f D) := by
  intro z _
  change f (i z) ∈ D
  rw [hi z]
  exact hb

/-- Restrict a representative over a tube and apply the connecting map. -/
def boundaryAlong (hb : b ∈ D) : Sec (push σ (syz J 1)) D →+ G.H 1 :=
  (Sheaf.H.map (BaseMap.adjoint i a) 1).comp
    (alongConnecting i (under_exact (row_exact J 0)) (image_le_pre i hi hb))

theorem boundaryAlong_res (e : V ≤ D) (hv : b ∈ V) (x : Sec (push σ (syz J 1)) D) :
    boundaryAlong σ J i hi a hv (rst _ e x) = boundaryAlong σ J i hi a (e hv) x := by
  change Sheaf.H.map (BaseMap.adjoint i a) 1
    (alongConnecting i (under_exact (row_exact J 0)) (image_le_pre i hi hv)
      (ANNS.ChapterII.OrderedCech.res _ (pre_le f e) x)) = _
  exact congrArg (Sheaf.H.map (BaseMap.adjoint i a) 1)
    (alongConnecting_res i (under_exact (row_exact J 0)) (image_le_pre i hi hv) (pre_le f e) x)

theorem boundaryAlong_zero (hb : b ∈ D) (x : Sec (push σ (syz J 1)) D)
    (hx : Cech.Boundary J 1 (upstairs σ _ D x)) :
    boundaryAlong σ J i hi a hb x = 0 := by
  obtain ⟨y, hy⟩ := hx
  have he : x = ((row J 0).map (SheafOfModules.toSheaf R)).g.hom.app (op (pre f D)) y := hy.symm
  change Sheaf.H.map (BaseMap.adjoint i a) 1
    (alongConnecting i (under_exact (row_exact J 0)) (image_le_pre i hi hb) x) = 0
  rw [he]
  have hh := alongConnecting_boundary i (under_exact (row_exact J 0)) (image_le_pre i hi hb) y
  simpa only [map_zero] using congrArg (Sheaf.H.map (BaseMap.adjoint i a) 1) hh

theorem boundaryAlong_top (x : Sec (syz J 1) ⊤) :
    boundaryAlong σ J i hi a (D := ⊤) trivial ((topSec σ _).symm x) =
      BaseMap.pullSheaf i a 1 (connecting J x) := by
  have hh := alongConnecting_top i (under_exact (row_exact J 0)) x
  exact congrArg (Sheaf.H.map (BaseMap.adjoint i a) 1) hh

end DirectImage

end ComplexGeometry
