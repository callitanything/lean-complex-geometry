module

public import ComplexGeometry.Algebra.Homological.Boundary.FirstBoundaryUnique
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicOpenDirect
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence

/-!
# First direct image on an open base, compatible with boundaries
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

variable (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))

/-- Base change to an open submanifold, with the analytic structure sheaf
on both the restricted base and the tube. -/
def firstIso :
    (functor F U).obj (higherDirectImage hp M 1) ≅
      higherDirectImage (contMDiff_tubeProjection hp U)
        ((functor E (fiberTube hp.continuous U)).obj M) 1 :=
  RightBoundary.firstIso (directIso hp U) (fun X ↦ injective_obj _ _ (Injective.under X)) M

theorem firstIso_naturality {A N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (f : A ⟶ N) :
    (functor F U).map (higherDirectImageMap hp 1 f) ≫ (firstIso hp U N).hom =
      (firstIso hp U A).hom ≫ higherDirectImageMap (contMDiff_tubeProjection hp U) 1
        ((functor E (fiberTube hp.continuous U)).map f) :=
  RightBoundary.firstIso_naturality (directIso hp U)
    (fun X ↦ injective_obj _ _ (Injective.under X)) f

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (h : S.ShortExact)

/-- This comparison preserves the boundary with source in degree zero,
including its sign. -/
theorem boundary_firstIso :
    (functor F U).map (rightDerivedBoundary h (holomorphicPushforward hp)) ≫
        (firstIso hp U S.X₁).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E (fiberTube hp.continuous U)))
          (holomorphicPushforward (contMDiff_tubeProjection hp U)) :=
  RightBoundary.boundary_firstIso (directIso hp U)
    (fun X ↦ injective_obj _ _ (Injective.under X)) h

end HolomorphicOpen

end ComplexGeometry
