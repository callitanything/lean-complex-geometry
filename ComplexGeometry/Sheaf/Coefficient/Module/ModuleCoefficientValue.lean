module

import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientProjection
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections

/-!
# A change of coefficients commutes with evaluation on every proper fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

namespace DirectImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : A ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

variable (K : InjectiveResolution (under M))

variable {P : Type} [AddCommGroup P] (a : GX (TopCat.of X) P ⟶ under M)
  (I : InjectiveResolution (GX (TopCat.of X) P)) {D V : Opens Y}

variable [T2Space X] (hp : IsProperMap p) (b : Y)
  {H : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥(p ⁻¹' {b}))}
  (d : under M ⟶ (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj H)
  (k : GX (TopCat.of ↥(p ⁻¹' {b})) P ⟶ H)
  (hk : a ≫ d = BaseMap.constant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) P ≫
    (BaseMap.push (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).map k)

include hk

theorem evaluation_coefficientSections (hb : b ∈ D) (s : S (constantImage p P 1).obj D) :
    (evaluation σ J (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) d).app hb
      (coefficientSections σ J K a D s) =
        Sheaf.H.map k 1 (constantValue p I hp b hb s) := by
  obtain ⟨V, e, hv, z, hz⟩ := exists_local_project p I s b hb
  let i := Trace.incl (X := TopCat.of X) (p ⁻¹' {b})
  have hi : ∀ z, p (i z) = b := fun z ↦ z.property
  calc
    (evaluation σ J i hi d).app hb (coefficientSections σ J K a D s) =
        (evaluation σ J i hi d).app hv (coefficientSections σ J K a V (project p I V z)) := by
      rw [hz, coefficientSections_res, (evaluation σ J i hi d).res e hv]
    _ = Sheaf.H.map k 1 (constantAlong I i (top_le_tube p i hi hv) z) :=
      evaluation_coefficientSections_project σ J K a I i hi d k hk hv z
    _ = Sheaf.H.map k 1 (constantValue p I hp b hb s) := by
      rw [← constantValue_res p I hp b e hv s, ← hz, constantValue_project]

end DirectImage

end ComplexGeometry
