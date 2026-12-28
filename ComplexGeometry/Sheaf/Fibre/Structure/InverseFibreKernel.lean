module

public import ComplexGeometry.Sheaf.Fibre.Structure.InverseFibreEvaluation
public import ComplexGeometry.Fibration.Tube.Comparison.ProperConnectingKernel

/-!
# Detection of the germ by the inverse image on a proper fibre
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

set_option backward.isDefEq.respectTransparency false

variable (b : Y) {D V : Opens Y}

variable [T2Space X] (hp : IsProperMap p)

include hp

theorem inverseFibreEvaluation_eq_zero_iff (hb : b ∈ D) (s : Sec (((direct σ).rightDerived 1).obj M) D) :
    (inverseFibreEvaluation σ J b).app hb s = 0 ↔
      ∃ (V : Opens Y) (e : V ≤ D), b ∈ V ∧ rst _ e s = 0 := by
  constructor
  · intro hz
    obtain ⟨V, e, hV, t, ht⟩ := exists_local_moduleProjection σ J hb s
    have hv : alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
        (under_exact (row_exact J 0))
        (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
          (b := b) (fun z ↦ z.property) hV) (upstairs σ (syz J 1) V t) = 0 := by
      rw [← inverseFibreEvaluation_moduleProjection σ J b hV t, ht,
        (inverseFibreEvaluation σ J b).res e hV]
      exact hz
    obtain ⟨W, w, hW, u, hu⟩ := exists_tube_boundary p hp (under_exact (row_exact J 0)) b hV _ hv
    have hπ : action (Cech.π σ J 1) W (rst _ w t) = 0 := by
      apply Cech.global_boundary σ
      change ∃ z, action (proj J 0) (pre (TopCat.ofHom p) W) z = _
      refine ⟨u, ?_⟩
      exact hu
    refine ⟨W, w.trans e, hW, ?_⟩
    have ha : action (moduleProjection σ J) W (rst _ w t) = 0 := by
      change action (Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv) W (rst _ w t) = 0
      rw [← action_comp, hπ, map_zero]
    rw [← rst_rst _ w e s, ← ht, ← action_res, ha]
  · rintro ⟨V, e, hV, hs⟩
    rw [← (inverseFibreEvaluation σ J b).res e hV, hs, map_zero]

end DirectImage

end ComplexGeometry
