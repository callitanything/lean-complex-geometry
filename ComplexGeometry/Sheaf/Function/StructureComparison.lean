module

import ComplexGeometry.Sheaf.Cohomology.Connecting.BoundaryLiftMaps
public import ComplexGeometry.Sheaf.StructureResolution.Basic
public import ComplexGeometry.Sheaf.Open.Structure.OpenStructureBoundary

/-!
# Comparing an exact sequence on a tube with the ambient resolution
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace StructureResolution

open HolomorphicOpen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (U : Opens Y)
  {L P : SheafOfModules.{0} (holomorphicStructureSheaf E (fiberTube hp.continuous U))}
  {a : SheafOfModules.unit (holomorphicStructureSheaf E (fiberTube hp.continuous U)) ⟶ L}
  {b : L ⟶ P} {z : a ≫ b = 0} (h : (ShortComplex.mk a b z).ShortExact)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward HolomorphicOpen.preservesHomology

local notation "T" => fiberTube hp.continuous U
local notation "H" => HolomorphicOpen.functor E T
local notation "G" => holomorphicPushforward (contMDiff_tubeProjection hp U)

/-- On a tube, compare any short exact presentation starting at the
intrinsic structure module to the restriction of the ambient one. -/
theorem exists_comparison :
    ∃ (u : L ⟶ (H).obj (middle E X)) (v : P ⟶ (H).obj (quotient E X)),
      a ≫ u = (unitIso E T).inv ≫ (H).map (inclusion E X) ∧ b ≫ v = u ≫ (H).map (projection E X) ∧
      ∀ (V : Opens U) (s : Sec ((G).obj P) V)
        (r : Sec (quotient E X) (fiberTube hp.continuous (up U V))),
        action (rightDerivedBoundary h G) V s = action (firstStructureIso hp U).hom V
          (action (boundary hp) (up U V) r) →
        lifts ((G).map ((H).map (projection E X))) (action ((G).map v) V s -
          (show Sec ((G).obj ((H).obj (quotient E X))) V from rst (quotient E X) (tube_up hp U V).le r)) := by
  let OX := SheafOfModules.unit (holomorphicStructureSheaf E X)
  have : CategoryTheory.Injective ((H).obj (injectiveSequence OX).X₂) :=
    injective_obj E T (CategoryTheory.Injective.under OX)
  exact RightBoundary.exists_maps_lift_sub (directIso hp U)
    (fun M ↦ injective_obj _ _ (CategoryTheory.Injective.under M))
    h (shortExact_injectiveSequence (SheafOfModules.unit (holomorphicStructureSheaf E X)))
    (unitIso E T)

end StructureResolution

end ComplexGeometry
