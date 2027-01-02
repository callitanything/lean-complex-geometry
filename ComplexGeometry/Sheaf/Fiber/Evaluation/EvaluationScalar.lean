module

import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingScalarAlong
import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjection
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeValue
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage

/-!
# Evaluating a local multiple on a fiber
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

variable {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {b : Y} (hi : ∀ z, p (i z) = b)
  {G : TopCat.Sheaf AddCommGrpCat.{0} Z} (d : under M ⟶ (BaseMap.push i).obj G)
  {D : Opens Y}
  (hb : b ∈ D) (r : Coeff S D)
  (hr : ∀ (W : Opens X) (e : W ≤ pre (TopCat.ofHom p) D) (s : Sec M W),
    BaseMap.sec i d W (ρ R e (pull σ D r) • s) = 0)

include hr

set_option backward.isDefEq.respectTransparency false in
theorem boundaryAlong_smul_eq_zero (x : Sec (push σ (syz J 1)) D) :
    boundaryAlong σ J i hi d hb (r • x) = 0 := by
  change classAlong i (under_exact (row_exact J 0)) d (image_le_pre i hi hb)
    (pull σ D r • upstairs σ (syz J 1) D x) = 0
  exact classAlong_smul_eq_zero i (image_le_pre i hi hb) (pull σ D r)
    (row_exact J 0) d hr (upstairs σ (syz J 1) D x)

set_option backward.isDefEq.respectTransparency false in
theorem evaluation_smul_eq_zero (s : Sec (((direct σ).rightDerived 1).obj M) D) :
    (evaluation σ J i hi d).app hb (r • s) = 0 := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_local_moduleProjection σ J hb s
  have hr' : ∀ (W : Opens X) (v : W ≤ pre (TopCat.ofHom p) V) (u : Sec M W),
      BaseMap.sec i d W (ρ R v (pull σ V (ρ S e r)) • u) = 0 := by
    intro W v u
    rw [← pull_res σ e, Oka.Transfer.rr]
    exact hr W (v.trans (pre_le (TopCat.ofHom p) e)) u
  rw [← (evaluation σ J i hi d).res e hv, rst_smul, ← ht, ← map_smul,
    evaluation_moduleProjection]
  exact boundaryAlong_smul_eq_zero σ J i hi d hv (ρ S e r) hr' t

end DirectImage

end ComplexGeometry
