module

public import ComplexGeometry.Sheaf.InverseImage.Along.BoundaryAlong
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermDescent
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryQuotient

/-!
# Evaluation of representatives and their local classes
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

/-- Local representatives can be evaluated along a map into a single fibre. -/
def syzygyEvaluation : GermEvaluation (push σ (syz J 1)) b (G.H 1) where
  app := fun hb ↦ boundaryAlong σ J i hi a hb
  res := fun e hv x ↦ boundaryAlong_res σ J i hi a e hv x

theorem syzygyEvaluation_killsKernel :
    (syzygyEvaluation σ J i hi a).KillsKernel (Cech.π σ J 1) := by
  intro D hb x hx
  obtain ⟨V, j, hv, hV⟩ := (Cech.quotient_zero σ x).mp hx b hb
  have hz := boundaryAlong_zero σ J i hi a hv (rst _ j x) hV
  rw [boundaryAlong_res] at hz
  exact hz

/-- Evaluation of a section of the quotient, independent of the representative. -/
def resolutionEvaluation : GermEvaluation (Cech.H σ J 1) b (G.H 1) :=
  (syzygyEvaluation σ J i hi a).descend (Cech.π σ J 1)
    (classProjection_epi σ J) (syzygyEvaluation_killsKernel σ J i hi a)

theorem resolutionEvaluation_action (h : b ∈ D) (x : Sec (push σ (syz J 1)) D) :
    (resolutionEvaluation σ J i hi a).app h (action (Cech.π σ J 1) D x) =
      boundaryAlong σ J i hi a h x := by
  exact (syzygyEvaluation σ J i hi a).descend_action
    (Cech.π σ J 1) (classProjection_epi σ J) (syzygyEvaluation_killsKernel σ J i hi a) h x

theorem resolutionEvaluation_edgeClass (x : (under M).H 1) :
    (resolutionEvaluation σ J i hi a).app (D := ⊤) trivial (edgeClass σ J x) =
      BaseMap.pullSheaf i a 1 x := by
  obtain ⟨y, rfl⟩ := connecting_surjective J x
  rw [edgeClass_connecting]
  change (resolutionEvaluation σ J i hi a).app (D := ⊤) trivial
    (action (Cech.π σ J 1) ⊤ ((topSec σ _).symm y)) = _
  exact (resolutionEvaluation_action σ J i hi a (D := ⊤) trivial
    ((topSec σ (syz J 1)).symm y)).trans (boundaryAlong_top σ J i hi a y)

end DirectImage

end ComplexGeometry
