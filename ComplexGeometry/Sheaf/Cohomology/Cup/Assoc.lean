module

public import ComplexGeometry.Sheaf.Cohomology.Cup.Yoneda
public import ComplexGeometry.Sheaf.Module.Tensor.Assoc

/-!
# Associativity of the product of extensions

The tensor product with `A ⊗ B` is the composite of the tensor products with
`B` and with `A`. Hence it is exact if both are, and the product is
associative, without a sign.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {p q s t u n : ℕ}

variable (A B) in
/-- The tensor product with `A ⊗ B` as a composite. -/
def moduleTensorLeftComp :
    moduleTensorLeft (moduleTensor A B) ≅ moduleTensorLeft B ⋙ moduleTensorLeft A :=
  NatIso.ofComponents (fun C ↦ moduleTensorAssoc A B C) fun {C C'} g ↦ by
    have h := moduleTensorAssoc_natural (𝟙 A) (𝟙 B) g
    rw [moduleTensorMap_id] at h
    exact h

theorem moduleTensorAssoc_unit :
    (moduleTensorUnit (moduleTensor A B)).inv ≫ (moduleTensorAssoc A B (unitModule E M)).hom =
      moduleTensorMap (𝟙 A) (moduleTensorUnit B).inv := by
  rw [Iso.inv_comp_eq]
  have h : (moduleTensorAssoc A B (unitModule E M)).hom ≫
      moduleTensorMap (𝟙 A) (moduleTensorUnit B).hom = (moduleTensorUnit (moduleTensor A B)).hom :=
    moduleTensor_triple_ext fun U a b g ↦ by
      change (moduleTensorMap (𝟙 A) (moduleTensorUnit B).hom).val.app (op U)
        ((moduleTensorAssoc A B (unitModule E M)).hom.val.app (op U)
          (sectionTensor (sectionTensor a b) g)) = _
      rw [moduleTensorAssoc_sectionTensor,moduleTensorMap_sectionTensor]
      refine (congrArg (sectionTensor a) (moduleTensorUnit_sectionTensor b g)).trans ?_
      exact (sectionTensor_smul _ a b).trans (moduleTensorUnit_sectionTensor (sectionTensor a b) g).symm
  rw [← h,Category.assoc,← moduleTensorMap_comp,Category.comp_id,Iso.hom_inv_id,moduleTensorMap_id,
    Category.comp_id]

variable [IsTensorExact A] [IsTensorExact B]

instance isTensorExact_moduleTensor : IsTensorExact (moduleTensor A B) :=
  ⟨preservesFiniteLimits_of_natIso (moduleTensorLeftComp A B).symm,
    preservesFiniteColimits_of_natIso (moduleTensorLeftComp A B).symm⟩

/-- The tensor product with `A ⊗ B` on extensions, through the associativity. -/
theorem extTensorLeft_moduleTensor {D : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (z : moduleExt D C q) :
    (extTensorLeft (moduleTensor A B) z).comp (Ext.mk₀ (moduleTensorAssoc A B C).hom)
      (add_zero q) = (Ext.mk₀ (moduleTensorAssoc A B D).hom).comp
        (extTensorLeft A (extTensorLeft B z)) (zero_add q) :=
  (Ext.mapExactFunctor_comp_mk₀_natTransApp z (moduleTensorLeftComp A B).hom).trans
    (congrArg (fun w ↦ (Ext.mk₀ (moduleTensorAssoc A B D).hom).comp w (zero_add q))
      (Ext.comp_mapExactFunctor z (moduleTensorLeft B) (moduleTensorLeft A)))

theorem tensorExt_moduleTensor (z : moduleExt (unitModule E M) C q) :
    (tensorExt (moduleTensor A B) z).comp (Ext.mk₀ (moduleTensorAssoc A B C).hom) (add_zero q) =
      extTensorLeft A (tensorExt B z) := by
  let e := extTensorLeft A (extTensorLeft B z)
  have h₁ : extTensorLeft A (tensorExt B z) =
      (Ext.mk₀ (moduleTensorMap (𝟙 A) (moduleTensorUnit B).inv)).comp e (zero_add q) :=
    (extTensorLeft_comp (Ext.mk₀ (moduleTensorUnit B).inv) (extTensorLeft B z) (zero_add q)).trans
      (congrArg (fun w ↦ Ext.comp w e (zero_add q)) (extTensorLeft_mk₀ _))
  refine (Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)).trans ?_
  refine (congrArg (fun w ↦ (Ext.mk₀ (moduleTensorUnit (moduleTensor A B)).inv).comp w
    (zero_add q)) (extTensorLeft_moduleTensor z)).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ e).trans ?_
  rw [h₁,moduleTensorAssoc_unit]

/-- The product of extensions is associative, without a sign. -/
theorem moduleYonedaCup_assoc (h : p + q = s) (k : s + t = n) (i : q + t = u) (j : p + u = n)
    (x : moduleCohomology A p) (y : moduleCohomology B q) (z : moduleCohomology C t) :
    moduleCohomologyMap n (moduleTensorAssoc A B C).hom (moduleYonedaCup k (moduleYonedaCup h x y) z) =
      moduleYonedaCup j x (moduleYonedaCup i y z) := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  obtain ⟨z,rfl⟩ := exists_extToCohomology z
  have h₁ : moduleYonedaCup i (extToCohomology y) (extToCohomology z) =
      extToCohomology (y.comp (tensorExt B z) i) :=
    (moduleYonedaCup_ext i _ z).trans (extToCohomology_comp y (tensorExt B z) i).symm
  rw [h₁,moduleYonedaCup_ext,moduleYonedaCup_ext,moduleYonedaCup_ext,← moduleCohomologyComp_mk₀,
    tensorExt_moduleTensor,tensorExt_comp,moduleExt.toAdditive_comp]
  exact moduleCohomologyComp_assoc x _ _ h k i j

end ComplexGeometry
