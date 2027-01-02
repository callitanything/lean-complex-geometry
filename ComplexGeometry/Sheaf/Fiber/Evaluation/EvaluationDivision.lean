module

import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberDivision
public import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberScalar

/-!
# Local divisibility via the cohomology of a fiber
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

variable {G : AbSheaf (TopCat.of ↥(p ⁻¹' {b}))}
  (d : under M ⟶ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj G)
  (hz : inverseFiberScalar σ (M := M) b hb r ≫ BaseMap.adjoint (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) d = 0)
  (hex : (ShortComplex.mk _ _ hz).ShortExact)
  [T2Space X] (hp : IsProperMap p)

include hp hex in
theorem exists_local_division_of_evaluation
    (s : Sec (((direct σ).rightDerived 1).obj M) D)
    (hs : (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) d).app hb s = 0) :
    ∃ (V : Opens Y) (e : V ≤ D), b ∈ V ∧
        ∃ t : Sec (((direct σ).rightDerived 1).obj M) V, rst _ e s = ρ S e r • t := by
  rw [evaluation_eq_inverseFiberEvaluation] at hs
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₂ hex ((inverseFiberEvaluation σ J b).app hb s) hs
  exact exists_local_division_of_inverseFiberEvaluation σ J b hb r hp s y hy

end DirectImage

end ComplexGeometry
