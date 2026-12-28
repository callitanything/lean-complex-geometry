module

public import ComplexGeometry.Sheaf.Module.Frame.RestrictedFrame

/-!
# Isomorphism carrying one specified frame to another
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {P M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

variable {s : HolomorphicModule.onOpen M U} {t : HolomorphicModule.onOpen N U}
  (hs : HolomorphicModule.IsFrame M s) (ht : HolomorphicModule.IsFrame N t)

/-- Send one frame to another over their common open. -/
def matchFrames : restrict U M ≅ restrict U N :=
  (frameIso hs).symm ≪≫ frameIso ht

theorem matchFrames_apply (V : Opens U) (a : Coeff (holomorphicStructureSheaf E X) (up U V)) :
    action (matchFrames hs ht).hom V (a • rst M (up_le U (Y := V)) s) =
      a • rst N (up_le U (Y := V)) t := by
  rw [← frameIso_hom_apply hs, ← frameIso_hom_apply ht]
  have h : (frameIso hs).hom ≫ (matchFrames hs ht).hom = (frameIso ht).hom := by
    simp [matchFrames]
  exact congrArg (fun f ↦ action f V a) h

theorem matchFrames_onSections (i : W ≤ U) (a : Coeff (holomorphicStructureSheaf E X) W) :
    onSections (matchFrames hs ht).hom i (a • rst M i s) = a • rst N i t := by
  unfold onSections
  erw [rst_smul M,rst_rst,matchFrames_apply,rst_smul N,Oka.Transfer.rr,ρ_id,rst_rst]

include hs in
theorem exists_smul_restriction (i : W ≤ U) (u : Sec M W) :
    ∃ a : Coeff (holomorphicStructureSheaf E X) W, a • rst M i s = u :=
  ⟨hs.coeff i u,hs.coeff_smul_frame i u⟩

end OpenImage

end ComplexGeometry
