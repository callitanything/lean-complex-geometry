module

public import ComplexGeometry.Sheaf.Fibre.Structure.InverseFibreEvaluation
public import ComplexGeometry.Fibration.Tube.Comparison.ProperConnectingLift

/-!
# Representing classes of the inverse image on a compact fibre
-/

public section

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

variable (b : Y) {D V : Opens Y}

variable [T2Space X] (hp : IsProperMap p)

include hp

variable (hb : b ∈ D)

include hb in
set_option backward.isDefEq.respectTransparency false in
theorem exists_inverseFibreEvaluation
    (y : Hs ((BaseMap.inv (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj (under M)) 1) :
    ∃ (V : Opens Y) (_ : V ≤ D) (hv : b ∈ V) (s : Sec (((direct σ).rightDerived 1).obj M) V),
      (inverseFibreEvaluation σ J b).app hv s = y := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_tube_lift p hp (under_exact (row_exact J 0)) b hb
    (Oka.Grauert.flasque (term J 0)) y
  let z : Sec (push σ (syz J 1)) V := (upstairs σ (syz J 1) V).symm t
  refine ⟨V, e, hv, action (moduleProjection σ J) V z, ?_⟩
  rw [inverseFibreEvaluation_moduleProjection]
  simpa only [z, AddEquiv.apply_symm_apply] using ht

end DirectImage

end ComplexGeometry
