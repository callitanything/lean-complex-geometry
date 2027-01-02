module

import ComplexGeometry.Fibration.Tube.Comparison.TubeStructureLift
import ComplexGeometry.Fibration.Residue.Pairing.PairingLifts
public import ComplexGeometry.Fibration.Residue.Pairing.FirstPairing
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# Common representatives for a chosen local section of the first image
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

/-- If the boundary is locally onto, a section of the first image with a
fixed ambient representative has local lifts in the new presentation that
compare to those same quotient germs. -/
theorem exists_common_lift {ι : Type*} {R : LineCocycle F Y ι}
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) {W : Opens U}
    (he : Epi ((resF W _).map (rightDerivedBoundary h G))) {y : U} (hy : y ∈ W)
    {B : Opens Y} (hb : y.val ∈ B) (r : R.sectionsOn B)
    (t : Sec (quotient E X) (fiberTube hp.continuous B))
    (ht : action (boundary hp) B t = action ρ.hom B r) :
    ∃ (V : Opens U) (i : up U V ≤ B), V ≤ W ∧ y ∈ V ∧
      ∃ s : Sec P (fiberTube (q).continuous V),
        action (rightDerivedBoundary h G) V s =
          action (firstLineIso hp ρ U).hom V (R.restrictSections i r) ∧
        IsLift a b s (sectionFamily (quotient E X) t) := by
  obtain ⟨V,i,j,hv,s,hs⟩ := lift_firstLineIso hp ρ he hy hb r
  have hc : action (rightDerivedBoundary h G) V s =
      action (firstStructureIso hp U).hom V
        (rst (holomorphicFirstDirectImage hp) i (action (boundary hp) B t)) := by
    rw [hs,ht]
    exact congrArg (action (firstStructureIso hp U).hom V) (action_res ρ.hom i r)
  obtain ⟨V',k,hy',hl⟩ := exists_isLift hp U h hv i s t hc
  refine ⟨V',(up_mono U k).trans i,k.trans j,hy',_,?_,hl⟩
  exact (action_res (rightDerivedBoundary h G) k s).trans
    ((congrArg (rst _ k) hs).trans
      (action_res (firstLineIso hp ρ U).hom k (R.restrictSections i r)).symm)

end StructureResolution

end ComplexGeometry
