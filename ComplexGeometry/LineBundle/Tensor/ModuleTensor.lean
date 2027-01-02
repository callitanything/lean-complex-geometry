module

public import ComplexGeometry.LineBundle.Tensor.FrameSections
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison
public import ComplexGeometry.Sheaf.Module.Tensor.Frame
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Module.Tensor.Basic
import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
import ComplexGeometry.Sheaf.Module.Coordinates.FrameTuple
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames

/-!
# Tensor products of line bundles and of their modules

The module of the product of two line bundles is the tensor product of
their modules. In the preferred frames sections are multiplied.
-/

@[expose] public noncomputable section

open Function TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HolomorphicModule

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι) (K : LineCocycle E X κ)
  {U V : Opens X}

/-- Multiplication of local sections in the preferred frames. -/
def sectionProduct (s : L.sectionsOn U) (t : K.sectionsOn U) : (L.tensor K).sectionsOn U :=
  (L.restrict U).tensorSections (K.restrict U) s t

theorem sectionProduct_apply (s : L.sectionsOn U) (t : K.sectionsOn U) (x : U) :
    (L.sectionProduct K s t).val x = s.val x * t.val x := rfl

/-- Multiplication as a bilinear map of modules. -/
def productBilinear : SectionBilinear L.moduleSheaf K.moduleSheaf (L.tensor K).moduleSheaf where
  map U := LinearMap.mk₂ (HolomorphicFunction E U)
    (fun (s : L.sectionsOn U) (t : K.sectionsOn U) ↦ L.sectionProduct K s t)
    (fun s s' t ↦ Subtype.ext (funext fun x ↦ add_mul (s.val x) (s'.val x) (t.val x)))
    (fun g s t ↦ Subtype.ext (funext fun x ↦ mul_assoc (g x) (s.val x) (t.val x)))
    (fun s t t' ↦ Subtype.ext (funext fun x ↦ mul_add (s.val x) (t.val x) (t'.val x)))
    (fun g s t ↦ Subtype.ext (funext fun x ↦ mul_left_comm (s.val x) (g x) (t.val x)))
  restrict_map _ _ _ := rfl

theorem bijective_productLift {j : κ} (h : U ≤ K.domain j) :
    Bijective ((productBilinear L K).lift.val.app (op U)) := by
  let k : onOpen K.moduleSheaf U := K.localFrame h
  have hk : IsFreeTuple (fun _ : Fin 1 ↦ k) :=
    (K.isFrame_of_ne_zero (K.localFrame_ne_zero h)).isFreeTuple
  let f := frameTensorEquiv L.moduleSheaf hk le_rfl
  let u : onOpen L.moduleSheaf U ≃ (Fin 1 → onOpen L.moduleSheaf U) := (Equiv.funUnique (Fin 1) _).symm
  have he : ⇑((productBilinear L K).lift.val.app (op U)) ∘ (⇑f ∘ ⇑u) = ⇑(L.tensorFrameEquiv K h) := by
    funext s
    have h₁ : f (u s) = sectionTensor s k := by
      refine (frameTensorEquiv_apply hk le_rfl (u s)).trans ?_
      rw [Fin.sum_univ_one,restrict_self]
      rfl
    refine (congrArg ((productBilinear L K).lift.val.app (op U)) h₁).trans ?_
    refine (SectionBilinear.lift_sectionTensor (productBilinear L K) s k).trans ?_
    apply Subtype.ext
    funext x
    exact (mul_comm _ _).trans (L.tensorFrameEquiv_apply K h s x).symm
  have hb : Bijective (⇑((productBilinear L K).lift.val.app (op U)) ∘ (⇑f ∘ ⇑u)) := by
    rw [he]
    exact (L.tensorFrameEquiv K h).bijective
  exact (Bijective.of_comp_iff _ (f.bijective.comp u.bijective)).mp hb

/-- The tensor product of the modules is the module of the product. -/
def tensorModuleIso : moduleTensor L.moduleSheaf K.moduleSheaf ≅ (L.tensor K).moduleSheaf :=
  isoOfBasis (fun U ↦ ((productBilinear L K).lift.val.app (op U)).hom)
    (fun _ _ i s ↦ restrict_app (productBilinear L K).lift i s)
    (fun U x hx ↦ ⟨U ⊓ K.domain (K.indexAt x),⟨hx,K.mem_domain x⟩,inf_le_left,
      L.bijective_productLift K inf_le_right⟩)

theorem tensorModuleIso_sectionTensor (s : L.sectionsOn U) (t : K.sectionsOn U) :
    (L.tensorModuleIso K).hom.val.app (op U)
      (sectionTensor (A := L.moduleSheaf) (B := K.moduleSheaf) s t) = L.sectionProduct K s t :=
  (isoOfBasis_hom_apply _ _ _ U _).trans
    (SectionBilinear.lift_sectionTensor (productBilinear L K) s t)

end LineCocycle

end ComplexGeometry
