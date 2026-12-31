module

public import ComplexGeometry.Algebra.Homological.Boundary.BoundarySquare
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicOpenFirst
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicOpenUnit
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# Base change for the first image of the structure module
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (U : Opens Y)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward preservesHomology

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)
local notation "T" => fiberTube hp.continuous U
local notation "OT" => SheafOfModules.unit (holomorphicStructureSheaf E T)
local notation "q" => contMDiff_tubeProjection hp U

def firstStructureIso :
    (functor F U).obj (holomorphicFirstDirectImage hp) ≅ holomorphicFirstDirectImage q :=
  firstIso hp U OX ≪≫ ((holomorphicPushforward q).rightDerived 1).mapIso (unitIso E T)

theorem firstStructureIso_hom :
    (firstStructureIso hp U).hom =
      (firstIso hp U OX).hom ≫ higherDirectImageMap q 1 (unitIso E T).hom := rfl

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (h : S.ShortExact)

/-- Compatibility with any boundary followed by a map of the left
term to the structure sheaf. -/
theorem boundary_firstStructureIso (a : S.X₁ ⟶ OX) :
    (functor F U).map
        (rightDerivedBoundary h (holomorphicPushforward hp) ≫ higherDirectImageMap hp 1 a) ≫
        (firstStructureIso hp U).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E T)) (holomorphicPushforward q) ≫
          higherDirectImageMap q 1 ((functor E T).map a ≫ (unitIso E T).hom) :=
  RightBoundary.boundary_iso_comp (directIso hp U)
    (fun X ↦ injective_obj _ _ (Injective.under X)) h a (unitIso E T)

end HolomorphicOpen

end ComplexGeometry
