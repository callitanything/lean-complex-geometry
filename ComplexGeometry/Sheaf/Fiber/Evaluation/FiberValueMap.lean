module

import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberEvaluation
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeValue

/-!
# Changing the target of evaluation along a fiber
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

variable (b : Y) {D : Opens Y}
  {G H : AbSheaf (TopCat.of ↥(p ⁻¹' {b}))}
  (d : under M ⟶ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj G)
  (hb : b ∈ D) (s : Sec (((direct σ).rightDerived 1).obj M) D)

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_comp_fiber (u : G ⟶ H) :
    (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
        (b := b) (fun z ↦ z.property)
        (d ≫ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).map u)).app hb s =
      Sheaf.H.map u 1 ((evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
        (b := b) (fun z ↦ z.property) d).app hb s) := by
  have he : BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
      (d ≫ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).map u) =
      BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) d ≫ u :=
    ((BaseMap.adj (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).homEquiv_naturality_right_symm d u)
  calc
    _ = Sheaf.H.map (BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
          (d ≫ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).map u)) 1
          ((inverseFiberEvaluation σ J b).app hb s) :=
      evaluation_eq_inverseFiberEvaluation σ J b _ hb s
    _ = Sheaf.H.map u 1 (Sheaf.H.map (BaseMap.adjoint
          (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) d) 1
          ((inverseFiberEvaluation σ J b).app hb s)) := by
      rw [he, BaseMap.map_compose]
    _ = _ := congrArg (Sheaf.H.map u 1)
      (evaluation_eq_inverseFiberEvaluation σ J b d hb s).symm

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_iso_fiber_eq_zero_iff (u : G ≅ H)
    (k : under M ⟶ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj H)
    (h : d ≫ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).map u.hom = k) :
    (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
        (b := b) (fun z ↦ z.property) k).app hb s = 0 ↔
      (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
        (b := b) (fun z ↦ z.property) d).app hb s = 0 := by
  rw [← h, evaluation_comp_fiber]
  constructor
  · intro hz
    have he := congrArg (Sheaf.H.map u.inv 1) hz
    rw [BaseMap.map_compose, u.hom_inv_id, Sheaf.H.map_id_apply, map_zero] at he
    exact he
  · intro hz
    rw [hz, map_zero]

end DirectImage

end ComplexGeometry
