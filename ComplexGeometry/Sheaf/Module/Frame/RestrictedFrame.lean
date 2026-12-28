module

public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
public import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient

/-!
# A frame on the ambient open as a trivialization on its subspace
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

variable {s : HolomorphicModule.onOpen M U} (hs : HolomorphicModule.IsFrame M s)

local notation "O" => SheafOfModules.unit (holomorphicStructureSheaf E X)

def frameIso : restrict U O ≅ restrict U M :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V ↦ (hs.coeff (up_le U (Y := unop V))).symm.toModuleIso) (by
        intro P Q f
        ext
        let a : HolomorphicFunction E (up U P.unop) := 1
        change holomorphicRestrict (up_mono U f.unop.le)
            (show HolomorphicFunction E (up U P.unop) from a) •
              HolomorphicModule.restrict M (up_le U) s =
          HolomorphicModule.restrict M (up_mono U f.unop.le)
            ((show HolomorphicFunction E (up U P.unop) from a) •
              HolomorphicModule.restrict M (up_le U) s)
        rw [map_smulₛₗ, HolomorphicModule.restrict_restrict]))

theorem frameIso_hom_apply (P : Opens U) (a : Coeff (holomorphicStructureSheaf E X) (up U P)) :
    action (frameIso hs).hom P a = a • rst M (up_le U (Y := P)) s := by
  change (((SheafOfModules.forget _).map (frameIso hs).hom).app (op P)) a = _
  simp only [frameIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

theorem frameIso_equation (g : M ⟶ O) (a : HolomorphicFunction E U)
    (h : action g U s = a) :
    (frameIso hs).hom ≫ (resF U _).map g = (localScalar a).app (restrict U O) := by
  ext P
  let u : Coeff (holomorphicStructureSheaf E X) (up U P.unop) := 1
  change action g _ (action (frameIso hs).hom P.unop u) =
    ρ (holomorphicStructureSheaf E X) (up_le U (Y := P.unop)) a * u
  erw [frameIso_hom_apply, map_smul, action_res, h]
  exact coeff_comm E X _ _ _

end OpenImage

end ComplexGeometry
