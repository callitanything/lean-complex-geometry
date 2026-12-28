module

public import ComplexGeometry.Sheaf.Function.Structure
public import Oka.OpenDirect

/-!
# Comparing the ambient and intrinsic structure sheaves on an open set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

/-- The two descriptions of a smaller open of an open submanifold. -/
def upEquiv (V : Opens U) : V ≃ₘ^∞⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ up U V where
  toFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  invFun x := ⟨⟨x.val,up_le U x.property⟩, (up_mem U _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (up U V) _).mp
    change ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      ((Subtype.val : U → X) ∘ (Subtype.val : V → U))
    exact contMDiff_subtypeVal.comp contMDiff_subtypeVal
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact contMDiff_subtypeVal

/-- The holomorphic structure sheaf on the open submanifold compared
to the restriction of the ambient ring sheaf. -/
def structureIso :
    holomorphicStructureSheaf E U ≅ ring U (holomorphicStructureSheaf E X) where
  hom := ⟨{
    app := fun V ↦ RingCat.ofHom (holomorphicPullback (upEquiv E U V.unop).symm.contMDiff)
    naturality := by intros; rfl }⟩
  inv := ⟨{
    app := fun V ↦ RingCat.ofHom (holomorphicPullback (upEquiv E U V.unop).contMDiff)
    naturality := by intros; rfl }⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem structureIso_hom_apply (V : Opens U) (g : HolomorphicFunction E V) (x : up U V) :
    (show HolomorphicFunction E (up U V) from (structureIso E U).hom.hom.app (op V) g) x =
      g ((upEquiv E U V).symm x) := rfl

theorem structureIso_inv_apply (V : Opens U) (g : HolomorphicFunction E (up U V)) (x : V) :
    (show HolomorphicFunction E V from (structureIso E U).inv.hom.app (op V) g) x =
      g (upEquiv E U V x) := rfl

end HolomorphicOpen

end ComplexGeometry
