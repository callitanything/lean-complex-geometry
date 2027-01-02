module

public import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberScalar
import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberKernel
import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberLift
import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarRestrict

/-!
# Divisibility of sections from divisibility on the inverse image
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

variable (hb : b ∈ D) (r : Coeff S D)

variable [T2Space X] (hp : IsProperMap p)

include hp in
set_option backward.isDefEq.respectTransparency false in
theorem exists_local_division_of_inverseFiberEvaluation
    (s : Sec (((direct σ).rightDerived 1).obj M) D)
    (y : Hs ((BaseMap.inv (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj (under M)) 1)
    (hy : Sheaf.H.map (inverseFiberScalar σ (M := M) b hb r) 1 y = (inverseFiberEvaluation σ J b).app hb s) :
    ∃ (V : Opens Y) (e : V ≤ D), b ∈ V ∧
        ∃ t : Sec (((direct σ).rightDerived 1).obj M) V, rst _ e s = ρ S e r • t := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_inverseFiberEvaluation σ J b hp hb y
  have hscalar : inverseFiberScalar σ (M := M) b hv (ρ S e r) =
      inverseFiberScalar σ (M := M) b hb r := by
    change localScalarAlong (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) _
      (pull σ V (ρ S e r)) M = localScalarAlong (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) _
      (pull σ D r) M
    rw [← pull_res σ e]
    exact (localScalarAlong_restrict _ _ _ M (pre_le (TopCat.ofHom p) e) _).symm
  have hz : (inverseFiberEvaluation σ J b).app hv (rst _ e s - ρ S e r • t) = 0 := by
    rw [map_sub, inverseFiberEvaluation_smul, ht, hscalar,
      (inverseFiberEvaluation σ J b).res e hv, hy, sub_self]
  obtain ⟨W, w, hw, he⟩ := (inverseFiberEvaluation_eq_zero_iff σ J b hp hv _).mp hz
  refine ⟨W, w.trans e, hw, rst _ w t, ?_⟩
  rw [show rst _ w (rst _ e s - ρ S e r • t) = rst _ w (rst _ e s) - rst _ w (ρ S e r • t) from map_sub _ _ _,
    rst_smul, rst_rst, Oka.Transfer.rr, sub_eq_zero] at he
  exact he

end DirectImage

end ComplexGeometry
