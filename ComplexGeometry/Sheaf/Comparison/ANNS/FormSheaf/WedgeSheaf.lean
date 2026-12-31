module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Module
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Wedge
public import ComplexGeometry.Sheaf.Module.Tensor.Maps

/-!
# Maps of sheaves given by products of forms

For two bundles paired by evaluation there are two kinds of maps between the short
exact sequences of closed forms, smooth forms and closed forms. The first
contracts a closed form of type `(0,0)`, on the left, with a form in the second
bundle. The second takes the product with a fixed closed form on the right. Both
commute with the Dolbeault operators without a sign.
-/

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open ComplexGeometry.ANNSComparison.ScalarForm

namespace ComplexGeometry.ANNSComparison.FormSheaf

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {r : ℕ}
variable {V W : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)]
variable {P : Presentation (coordinateAtlas E M e) V r} {Q : Presentation (coordinateAtlas E M e) W r}
variable (B : Partners P Q) (k l i j : ℕ)

/-- The contraction of a holomorphic section with a smooth form, on sections. -/
def contractSmoothBilinear : SectionBilinear (closedFormSheaf E M e P 0 0)
    (smoothFormSheaf E M e Q k j) (smoothFormSheaf E M e (trivialLine _) k j) where
  map U := LinearMap.mk₂ (HolomorphicFunction E U)
    (fun (v : closedSubmodule P 0 0 U) (w : Q.Form U k j) ↦
      (wedge B v.val w (Nat.zero_add j) : (trivialLine _).Form U k j))
    (fun v v' w ↦ wedge_add_left B v.val v'.val w (Nat.zero_add j))
    (fun f v w ↦ wedge_smul_left B ((structureIso E M e).inv.hom.app (op U) f) v.val w (Nat.zero_add j))
    (fun v w w' ↦ wedge_add_right B v.val w w' (Nat.zero_add j))
    (fun f v w ↦ wedge_smul_right B ((structureIso E M e).inv.hom.app (op U) f) v.val w (Nat.zero_add j))
  restrict_map h v w := restrict_wedge B h v.val w (Nat.zero_add j)

/-- The contraction of a holomorphic section with a closed form, on sections. -/
def contractClosedBilinear : SectionBilinear (closedFormSheaf E M e P 0 0)
    (closedFormSheaf E M e Q k j) (closedFormSheaf E M e (trivialLine _) k j) where
  map U := LinearMap.mk₂ (HolomorphicFunction E U)
    (fun (v : closedSubmodule P 0 0 U) (w : closedSubmodule Q k j U) ↦
      (⟨wedge B v.val w.val (Nat.zero_add j),
        dbar_wedge_eq_zero B v.val w.val v.property w.property (Nat.zero_add j)⟩ :
          closedSubmodule (trivialLine _) k j U))
    (fun v v' w ↦ Subtype.ext (wedge_add_left B v.val v'.val w.val (Nat.zero_add j)))
    (fun f v w ↦ Subtype.ext
      (wedge_smul_left B ((structureIso E M e).inv.hom.app (op U) f) v.val w.val (Nat.zero_add j)))
    (fun v w w' ↦ Subtype.ext (wedge_add_right B v.val w.val w'.val (Nat.zero_add j)))
    (fun f v w ↦ Subtype.ext
      (wedge_smul_right B ((structureIso E M e).inv.hom.app (op U) f) v.val w.val (Nat.zero_add j)))
  restrict_map h v w := Subtype.ext (restrict_wedge B h v.val w.val (Nat.zero_add j))

theorem contractClosed_inclusion : (contractClosedBilinear E M e B k j).lift ≫
    inclusion E M e (trivialLine _) k j =
      moduleTensorMap (𝟙 _) (inclusion E M e Q k j) ≫ (contractSmoothBilinear E M e B k j).lift := by
  refine moduleTensor_hom_ext fun U v w ↦ ?_
  refine (congrArg ((inclusion E M e (trivialLine _) k j).val.app (op U))
    ((contractClosedBilinear E M e B k j).lift_sectionTensor v w)).trans ?_
  refine Eq.trans ?_ (congrArg ((contractSmoothBilinear E M e B k j).lift.val.app (op U))
    (moduleTensorMap_sectionTensor (𝟙 _) (inclusion E M e Q k j) v w)).symm
  exact ((contractSmoothBilinear E M e B k j).lift_sectionTensor v _).symm

theorem contractSmooth_differential : (contractSmoothBilinear E M e B k j).lift ≫
    differential E M e (trivialLine _) k j =
      moduleTensorMap (𝟙 _) (differential E M e Q k j) ≫
        (contractClosedBilinear E M e B k (j + 1)).lift := by
  refine moduleTensor_hom_ext fun U v w ↦ ?_
  refine (congrArg ((differential E M e (trivialLine _) k j).val.app (op U))
    ((contractSmoothBilinear E M e B k j).lift_sectionTensor v w)).trans ?_
  refine Eq.trans ?_ (congrArg ((contractClosedBilinear E M e B k (j + 1)).lift.val.app (op U))
    (moduleTensorMap_sectionTensor (𝟙 _) (differential E M e Q k j) v w)).symm
  refine Eq.trans ?_ ((contractClosedBilinear E M e B k (j + 1)).lift_sectionTensor v _).symm
  exact Subtype.ext (dbar_wedge_of_closed_left B v.val w v.property)

variable {k l}

/-- The product with a closed form on the right, on smooth forms. -/
def wedgeSmooth (w : closedSubmodule Q k l ⊤) :
    smoothFormSheaf E M e P 0 i ⟶ smoothFormSheaf E M e (trivialLine _) k (l + i) :=
  ofSections _ (fun U ↦
    { toFun := fun v : P.Form U 0 i ↦
        (wedge B v (Q.restrictForm k l le_top w.val) (Nat.add_comm i l) :
          (trivialLine _).Form U k (l + i))
      map_add' := fun v v' ↦ wedge_add_left B v v' _ (Nat.add_comm i l)
      map_smul' := fun f v ↦ wedge_smul_left B ((structureIso E M e).inv.hom.app (op U) f) v _ (Nat.add_comm i l) })
    fun h v ↦ restrict_wedge B h v _ (Nat.add_comm i l)

theorem dbar_restrict (w : closedSubmodule Q k l ⊤) (U : Opens M) :
    Q.dbar U k l (Q.restrictForm k l le_top w.val) = 0 :=
  (congrArg (Q.restrictForm k (l + 1) (le_top : U ≤ ⊤)) w.property).trans (map_zero _)

/-- The product with a closed form on the right, on closed forms. -/
def wedgeClosed (w : closedSubmodule Q k l ⊤) :
    closedFormSheaf E M e P 0 i ⟶ closedFormSheaf E M e (trivialLine _) k (l + i) :=
  ofSections _ (fun U ↦
    { toFun := fun v : closedSubmodule P 0 i U ↦
        (⟨wedge B v.val (Q.restrictForm k l le_top w.val) (Nat.add_comm i l),
          dbar_wedge_eq_zero B v.val _ v.property (dbar_restrict E M e w U) (Nat.add_comm i l)⟩ :
            closedSubmodule (trivialLine _) k (l + i) U)
      map_add' := fun v v' ↦ Subtype.ext (wedge_add_left B v.val v'.val _ (Nat.add_comm i l))
      map_smul' := fun f v ↦ Subtype.ext
        (wedge_smul_left B ((structureIso E M e).inv.hom.app (op U) f) v.val _ (Nat.add_comm i l)) })
    fun h v ↦ Subtype.ext (restrict_wedge B h v.val _ (Nat.add_comm i l))

theorem wedgeClosed_inclusion (w : closedSubmodule Q k l ⊤) :
    wedgeClosed E M e B i w ≫ inclusion E M e (trivialLine _) k (l + i) =
      inclusion E M e P 0 i ≫ wedgeSmooth E M e B i w := by
  ext U v
  rfl

theorem wedgeSmooth_differential (w : closedSubmodule Q k l ⊤) :
    wedgeSmooth E M e B i w ≫ differential E M e (trivialLine _) k (l + i) =
      differential E M e P 0 i ≫ wedgeClosed E M e B (i + 1) w := by
  ext U v
  exact Subtype.ext (dbar_wedge_of_closed_right B v _ (dbar_restrict E M e w U.unop)
    (Nat.add_comm i l))

end ComplexGeometry.ANNSComparison.FormSheaf
