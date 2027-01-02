module

import ComplexGeometry.Sheaf.StructureResolution.StructureLiftRestriction
import ComplexGeometry.Sheaf.Function.StructureComparison
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
public import ComplexGeometry.Sheaf.Open.Structure.OpenStructureBoundary
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# Common representatives on smaller tubes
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
local notation "q" => contMDiff_tubeProjection hp U

/-- Given a local representative and an ambient one of the same first-image
section, compare them on the whole inverse image of a smaller neighborhood. -/
theorem exists_isLift {V : Opens U} {B : Opens Y} {y : U} (hy : y ∈ V) (i : up U V ≤ B)
    (s : Sec P (fiberTube (q).continuous V)) (r : Sec (quotient E X) (fiberTube hp.continuous B))
    (he : action (rightDerivedBoundary h G) V s =
      action (firstStructureIso hp U).hom V
        (rst (holomorphicFirstDirectImage hp) i (action (boundary hp) B r))) :
    ∃ (W : Opens U) (j : W ≤ V), y ∈ W ∧
      IsLift a b (rst P (fiberTube_mono (q).continuous j) s) (sectionFamily (quotient E X) r) := by
  obtain ⟨u,v,hu,hv,hl⟩ := exists_comparison hp U h
  let r' := rst (quotient E X) (fiberTube_mono hp.continuous i) r
  have he' : action (rightDerivedBoundary h G) V s =
      action (firstStructureIso hp U).hom V (action (boundary hp) (up U V) r') :=
    he.trans (congrArg (action (firstStructureIso hp U).hom V)
      (action_res (boundary hp) i r).symm)
  obtain ⟨W,j,hw,t,ht⟩ := hl V s r' he' y hy
  refine ⟨W,j,hw,isLift_of_restricted_eq hu hv
    ((tube_up hp U V).le.trans (fiberTube_mono hp.continuous i))
    (fiberTube_mono (q).continuous j) (w := t) ?_⟩
  have hr := rst_rst (quotient E X) (tube_up hp U V).le (fiberTube_mono hp.continuous i) r
  unfold r' at ht
  erw [hr] at ht
  exact ht

end StructureResolution

end ComplexGeometry
