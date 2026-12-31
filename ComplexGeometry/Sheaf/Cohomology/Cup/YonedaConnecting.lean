module

public import ComplexGeometry.Sheaf.Cohomology.Cup.Yoneda
public import ComplexGeometry.Algebra.Homological.Boundary.NineDiagram

/-!
# The connecting map of the first factor

For a short exact sequence `S` which stays exact after the tensor product with
every module, and whose terms have exact tensor products, the extension class of `S` passes through the action of the terms
of `S` on an extension of degree `q` with the sign `(-1)^q`. The sign comes from
the anticommutation of two connecting classes, once for each degree.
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
  {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {p q n : ℕ}

/-- A map of second factors, on the tensor products with a short complex. -/
def tensorRightMap (S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)))
    (g : B ⟶ C) : S.map (moduleTensorRight B) ⟶ S.map (moduleTensorRight C) where
  τ₁ := moduleTensorMap (𝟙 S.X₁) g
  τ₂ := moduleTensorMap (𝟙 S.X₂) g
  τ₃ := moduleTensorMap (𝟙 S.X₃) g
  comm₁₂ := moduleTensorMap_exchange S.f g
  comm₂₃ := moduleTensorMap_exchange S.g g

/-- The tensor product of two short complexes, with rows `S ⊗ T.Xᵢ`. -/
def tensorDiagram (S T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))) :
    ShortComplex (ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))) where
  X₁ := S.map (moduleTensorRight T.X₁)
  X₂ := S.map (moduleTensorRight T.X₂)
  X₃ := S.map (moduleTensorRight T.X₃)
  f := tensorRightMap S T.f
  g := tensorRightMap S T.g
  zero := by
    have h (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) :
        moduleTensorMap (𝟙 A) T.f ≫ moduleTensorMap (𝟙 A) T.g = 0 :=
      (T.map (moduleTensorLeft A)).zero
    ext1
    · exact h S.X₁
    · exact h S.X₂
    · exact h S.X₃

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

/-- The class of the tensor product of a short exact sequence with `B`. -/
def rightExtClass (hS : ∀ B, (S.map (moduleTensorRight B)).ShortExact)
    (B : SheafOfModules.{0} (holomorphicStructureSheaf E M)) :
    moduleExt (moduleTensor S.X₃ B) (moduleTensor S.X₁ B) 1 := (hS B).extClass

variable [IsTensorExact S.X₁] [IsTensorExact S.X₂] [IsTensorExact S.X₃]
  (hS : ∀ B, (S.map (moduleTensorRight B)).ShortExact)

include hS in
/-- The class of `S` and the class of `T`, in the two orders. -/
theorem extClass_tensor_anticomm
    {T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))} (hT : T.ShortExact) :
    (rightExtClass hS T.X₃).comp (extTensorLeft S.X₁ hT.extClass) (show 1 + 1 = 2 from rfl) +
      Ext.comp (extTensorLeft S.X₃ hT.extClass) (rightExtClass hS T.X₁) (show 1 + 1 = 2 from rfl) =
        0 := by
  have h := NineDiagram.extClass_anticomm (D := tensorDiagram S T) (hS T.X₁) (hS T.X₂) (hS T.X₃)
    (hT.map_of_exact (moduleTensorLeft S.X₁)) (hT.map_of_exact (moduleTensorLeft S.X₂))
    (hT.map_of_exact (moduleTensorLeft S.X₃))
  rw [extTensorLeft_extClass,extTensorLeft_extClass]
  exact h

/-- The class of `S` passes an extension of degree `q` with the sign `(-1)^q`. -/
theorem rightExtClass_comp (q : ℕ) :
    ∀ {B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (y : moduleExt B C q),
      (rightExtClass hS B).comp (extTensorLeft S.X₁ y) (Nat.add_comm 1 q) =
        (-1 : ℤ) ^ q • Ext.comp (extTensorLeft S.X₃ y) (rightExtClass hS C) rfl := by
  induction q with
  | zero =>
    intro B C y
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [extTensorLeft_mk₀,extTensorLeft_mk₀,pow_zero,one_smul]
    exact ShortComplex.ShortExact.extClass_naturality (hS B) (hS C) (tensorRightMap S g)
  | succ q ih =>
    intro B C y
    let T := ANNS.ChapterII.Underlying.sequence C
    have hT : T.ShortExact := ANNS.ChapterII.Underlying.short C
    obtain ⟨z,rfl⟩ := Ext.covariant_sequence_exact₁ _ hT y (Ext.eq_zero_of_injective _) rfl
    let e₁ : moduleExt (moduleTensor S.X₁ T.X₃) (moduleTensor S.X₁ C) 1 :=
      extTensorLeft S.X₁ hT.extClass
    let e₃ : moduleExt (moduleTensor S.X₃ T.X₃) (moduleTensor S.X₃ C) 1 :=
      extTensorLeft S.X₃ hT.extClass
    let z₁ : moduleExt (moduleTensor S.X₁ B) (moduleTensor S.X₁ T.X₃) q := extTensorLeft S.X₁ z
    let z₃ : moduleExt (moduleTensor S.X₃ B) (moduleTensor S.X₃ T.X₃) q := extTensorLeft S.X₃ z
    let k := rightExtClass hS
    have ha : (k T.X₃).comp e₁ (show 1 + 1 = 2 from rfl) =
        -e₃.comp (k C) (show 1 + 1 = 2 from rfl) :=
      eq_neg_of_add_eq_zero_left (extClass_tensor_anticomm hS hT)
    have h₁ : extTensorLeft S.X₁ (z.comp hT.extClass rfl) = z₁.comp e₁ rfl :=
      extTensorLeft_comp z hT.extClass rfl
    have h₃ : extTensorLeft S.X₃ (z.comp hT.extClass rfl) = z₃.comp e₃ rfl :=
      extTensorLeft_comp z hT.extClass rfl
    rw [h₁,h₃]
    calc (k B).comp (z₁.comp e₁ rfl) (Nat.add_comm 1 (q + 1))
        = ((k B).comp z₁ (Nat.add_comm 1 q)).comp e₁ rfl :=
          (Ext.comp_assoc _ _ _ (Nat.add_comm 1 q) rfl (by omega)).symm
      _ = ((-1 : ℤ) ^ q • z₃.comp (k T.X₃) rfl).comp e₁ rfl :=
          congrArg (fun w ↦ Ext.comp w e₁ rfl) (ih z)
      _ = (-1 : ℤ) ^ q • (z₃.comp (k T.X₃) rfl).comp e₁ rfl :=
          map_zsmul ((Ext.bilinearComp _ _ _ (q + 1) 1 (q + 1 + 1) rfl).flip e₁) _ _
      _ = (-1 : ℤ) ^ q • z₃.comp ((k T.X₃).comp e₁ (show 1 + 1 = 2 from rfl)) rfl :=
          congrArg (fun w ↦ (-1 : ℤ) ^ q • w) (Ext.comp_assoc _ _ _ rfl rfl (by omega))
      _ = (-1 : ℤ) ^ (q + 1) • (z₃.comp e₃ rfl).comp (k C) rfl := by
          rw [ha,Ext.comp_neg,pow_succ,mul_neg_one,neg_smul,smul_neg]
          exact congrArg (fun w ↦ -((-1 : ℤ) ^ q • w))
            (Ext.comp_assoc _ _ _ rfl rfl (by omega)).symm

omit [IsTensorExact S.X₁] [IsTensorExact S.X₂] [IsTensorExact S.X₃] in
/-- The class of `S`, read through the unit of the tensor product. -/
theorem extClass_comp_unit (hS' : S.ShortExact) :
    (show moduleExt S.X₃ S.X₁ 1 from hS'.extClass).comp (Ext.mk₀ (moduleTensorUnit S.X₁).inv)
      (add_zero 1) = (Ext.mk₀ (moduleTensorUnit S.X₃).inv).comp
        (rightExtClass hS (unitModule E M)) (zero_add 1) := by
  have h {A A' : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (f : A ⟶ A') :
      (moduleTensorUnit A).inv ≫ moduleTensorMap f (𝟙 (unitModule E M)) =
        f ≫ (moduleTensorUnit A').inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,← moduleTensorUnit_natural,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  exact ShortComplex.ShortExact.extClass_naturality hS' (hS (unitModule E M))
    { τ₁ := (moduleTensorUnit S.X₁).inv, τ₂ := (moduleTensorUnit S.X₂).inv
      τ₃ := (moduleTensorUnit S.X₃).inv, comm₁₂ := h S.f, comm₂₃ := h S.g }

/-- The class of `S` before the tensor product with an extension of degree `q`. -/
theorem extClass_comp_tensorExt (hS' : S.ShortExact) (y : moduleExt (unitModule E M) B q) :
    (show moduleExt S.X₃ S.X₁ 1 from hS'.extClass).comp (tensorExt S.X₁ y) (Nat.add_comm 1 q) =
      (-1 : ℤ) ^ q • (tensorExt S.X₃ y).comp (rightExtClass hS B) rfl := by
  let e : moduleExt S.X₃ S.X₁ 1 := hS'.extClass
  let u₁ : moduleExt S.X₁ (moduleTensor S.X₁ (unitModule E M)) 0 :=
    Ext.mk₀ (moduleTensorUnit S.X₁).inv
  let u₃ : moduleExt S.X₃ (moduleTensor S.X₃ (unitModule E M)) 0 :=
    Ext.mk₀ (moduleTensorUnit S.X₃).inv
  let k := rightExtClass hS
  let y₁ := extTensorLeft S.X₁ y
  let y₃ := extTensorLeft S.X₃ y
  calc e.comp (u₁.comp y₁ (zero_add q)) (Nat.add_comm 1 q)
      = (e.comp u₁ (add_zero 1)).comp y₁ (Nat.add_comm 1 q) :=
        (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add q) (by omega)).symm
    _ = (u₃.comp (k _) (zero_add 1)).comp y₁ (Nat.add_comm 1 q) :=
        congrArg (fun w ↦ Ext.comp w y₁ (Nat.add_comm 1 q)) (extClass_comp_unit hS hS')
    _ = u₃.comp ((k _).comp y₁ (Nat.add_comm 1 q)) (zero_add _) :=
        Ext.comp_assoc _ _ _ (zero_add 1) (Nat.add_comm 1 q) (by omega)
    _ = u₃.comp ((-1 : ℤ) ^ q • y₃.comp (k B) rfl) (zero_add _) :=
        congrArg (fun w ↦ u₃.comp w (zero_add _)) (rightExtClass_comp hS q y)
    _ = (-1 : ℤ) ^ q • u₃.comp (y₃.comp (k B) rfl) (zero_add _) :=
        map_zsmul (Ext.bilinearComp _ _ _ 0 (q + 1) (q + 1) (zero_add _) u₃) _ _
    _ = (-1 : ℤ) ^ q • (u₃.comp y₃ (zero_add q)).comp (k B) rfl :=
        congrArg (fun w ↦ (-1 : ℤ) ^ q • w)
          (Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)).symm

/-- The connecting map of the first factor. The product here is normalized for
the second factor, so the degree of `y` gives a sign. -/
theorem moduleYonedaCup_δ_left (hS' : S.ShortExact) (h : p + q = n) (x : moduleCohomology S.X₃ p)
    (y : moduleCohomology B q) :
    moduleYonedaCup (show p + 1 + q = n + 1 by omega) (moduleCohomologyδ hS' p x) y =
      (-1 : ℤ) ^ q • moduleCohomologyδ (shortExact_moduleTensorRight hS' B) n (moduleYonedaCup h x y) := by
  have hS := shortExact_moduleTensorRight hS'
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  let e : moduleExt S.X₃ S.X₁ 1 := hS'.extClass
  have hx : moduleCohomologyδ hS' p x = moduleCohomologyComp rfl x e.toAdditive :=
    (congrArg (moduleCohomologyComp rfl x) (moduleExt.toAdditive_extClass hS')).symm
  have h₁ : moduleCohomologyComp (show p + 1 + q = n + 1 by omega)
      (moduleCohomologyComp rfl x e.toAdditive) (tensorExt S.X₁ y).toAdditive =
        moduleCohomologyComp (show p + (q + 1) = n + 1 by omega) x
          (moduleExt.toAdditive (e.comp (tensorExt S.X₁ y) (Nat.add_comm 1 q))) :=
    (moduleCohomologyComp_assoc x _ _ rfl _ (Nat.add_comm 1 q) _).trans
      (congrArg (moduleCohomologyComp _ x) (moduleExt.toAdditive_comp e _ _).symm)
  rw [hx,moduleYonedaCup_ext,moduleYonedaCup_ext,h₁,extClass_comp_tensorExt hS hS' y,map_zsmul,map_zsmul]
  exact congrArg (fun w ↦ (-1 : ℤ) ^ q • w)
    (moduleCohomologyComp_extClass (hS B) h x (tensorExt S.X₃ y))

end ComplexGeometry
