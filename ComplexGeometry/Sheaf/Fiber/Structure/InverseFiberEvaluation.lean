module

public import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjection
public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong

/-!
# The inverse image of the ambient sheaf on a fiber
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

variable (b : Y) {D V : Opens Y}

abbrev inverseFiberEvaluation :=
  evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
    (b := b) (fun z ↦ z.property) (BaseMap.unit (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (under M))

set_option backward.isDefEq.respectTransparency false in
theorem inverseFiberEvaluation_moduleProjection (hb : b ∈ D) (z : Sec (push σ (syz J 1)) D) :
    (inverseFiberEvaluation σ J b).app hb (action (moduleProjection σ J) D z) =
      alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (under_exact (row_exact J 0))
        (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) hb)
        (upstairs σ (syz J 1) D z) := by
  rw [evaluation_moduleProjection]
  change Sheaf.H.map (BaseMap.adjoint _ (BaseMap.unit _ (under M))) 1 _ = _
  have he : BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
      (BaseMap.unit _ (under M)) = 𝟙 _ := by
    apply ((BaseMap.adj _).homEquiv _ _).injective
    simp [BaseMap.adjoint, BaseMap.unit]
  rw [he]
  change Sheaf.H.map (𝟙 ((BaseMap.inv (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj (under M))) 1
    (alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (under_exact (row_exact J 0))
      (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) hb)
      (upstairs σ (syz J 1) D z)) = _
  exact Sheaf.H.map_id_apply _

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_eq_inverseFiberEvaluation
    {G : AbSheaf (TopCat.of ↥(p ⁻¹' {b}))} (d : under M ⟶ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj G)
    (hb : b ∈ D) (s : Sec (((direct σ).rightDerived 1).obj M) D) :
    (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) d).app hb s =
      Sheaf.H.map (BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) d) 1
        ((inverseFiberEvaluation σ J b).app hb s) := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_local_moduleProjection σ J hb s
  rw [← (evaluation σ J _ _ d).res e hv, ← ht, evaluation_moduleProjection]
  rw [← (inverseFiberEvaluation σ J b).res e hv, ← ht,
    inverseFiberEvaluation_moduleProjection]
  rfl

end DirectImage

end ComplexGeometry
