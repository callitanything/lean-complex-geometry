module

public import ComplexGeometry.Sheaf.Function.Structure
public import Oka.OpenDirect

/-!
# Comparing the ambient and intrinsic structure sheaves on an open set
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

/-- Regard an open subset of an open subset as an open subset of the ambient space. -/
@[expose] def ambientOpen {X : Type*} [TopologicalSpace X] (U : Opens X) (V : Opens U) : Opens X :=
  (Opens.isOpenEmbedding (X := TopCat.of X) U).functor.obj V

/-- An ambient point belongs to the image precisely when it comes from the smaller open set. -/
theorem ambientOpen_mem {X : Type*} [TopologicalSpace X] (U : Opens X) (V : Opens U) (x : X) :
    x ∈ ambientOpen U V ↔ ∃ y : U, y ∈ V ∧ y.val = x := Iff.rfl

section OpenEquiv

variable {X : Type*} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

/-- The two descriptions of a smaller open of an open submanifold. -/
@[expose] def upEquiv (V : Opens U) : V ≃ₘ^∞⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ ambientOpen U V where
  toFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  invFun x := by
    have hx : x.val ∈ U := by
      obtain ⟨y, _, he⟩ := (ambientOpen_mem U V x.val).mp x.property
      exact he ▸ y.property
    refine ⟨⟨x.val, hx⟩, ?_⟩
    obtain ⟨y, hy, he⟩ := (ambientOpen_mem U V x.val).mp x.property
    have h : (⟨x.val, hx⟩ : U) = y := Subtype.ext he.symm
    simpa only [h] using hy
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (ambientOpen U V) _).mp
    change ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      ((Subtype.val : U → X) ∘ (Subtype.val : V → U))
    exact contMDiff_subtypeVal.comp contMDiff_subtypeVal
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact contMDiff_subtypeVal

/-- The open-submanifold equivalence preserves the ambient point. -/
theorem upEquiv_apply (V : Opens U) (x : V) : (upEquiv E U V x).val = x.val.val := rfl

/-- The inverse open-submanifold equivalence preserves the ambient point. -/
theorem upEquiv_symm_apply (V : Opens U) (x : ambientOpen U V) :
    ((upEquiv E U V).symm x).val.val = x.val := rfl

end OpenEquiv

variable {X : Type} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

/-- The holomorphic structure sheaf on the open submanifold compared
to the restriction of the ambient ring sheaf. -/
@[expose] def structureIso :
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
