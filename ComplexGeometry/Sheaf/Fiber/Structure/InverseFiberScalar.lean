module

public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingScalarAlong
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarRestrict
public import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberEvaluation
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarNaturality

/-!
# Multiplication by base functions before and after restriction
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

variable (hb : b ∈ D) (r : Coeff S D)

/-- Scalar multiplication by the pullback of a base function, on the
inverse image of the sheaf on the source. -/
abbrev inverseFiberScalar := localScalarAlong (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
    (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) hb)
    (pull σ D r) M

set_option backward.isDefEq.respectTransparency false in
theorem inverseFiberEvaluation_smul (s : Sec (((direct σ).rightDerived 1).obj M) D) :
    (inverseFiberEvaluation σ J b).app hb (r • s) =
      Sheaf.H.map (inverseFiberScalar σ (M := M) b hb r) 1
        ((inverseFiberEvaluation σ J b).app hb s) := by
  obtain ⟨V, e, hv, t, ht⟩ := exists_local_moduleProjection σ J hb s
  rw [← (inverseFiberEvaluation σ J b).res e hv, rst_smul, ← ht, ← map_smul,
    inverseFiberEvaluation_moduleProjection]
  rw [← (inverseFiberEvaluation σ J b).res e hv, ← ht,
    inverseFiberEvaluation_moduleProjection]
  change alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))
    (under_exact (row_exact J 0)) _ (pull σ V (ρ S e r) • upstairs σ (syz J 1) V t) = _
  rw [alongConnecting_smul _ _ _ (row_exact J 0)]
  congr 2
  change localScalarAlong (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) _
    (pull σ V (ρ S e r)) M = localScalarAlong (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) _
    (pull σ D r) M
  rw [← pull_res σ e]
  exact (localScalarAlong_restrict _ _ _ M (pre_le (TopCat.ofHom p) e) _).symm

end DirectImage

end ComplexGeometry
