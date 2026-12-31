module

public import ComplexGeometry.Sheaf.Cohomology.ModuleExt
public import ComplexGeometry.Sheaf.Module.Scalar.Function
public import ComplexGeometry.Sheaf.Module.Tensor.Exact

/-!
# The product by composition of extensions

For a module `A` such that the tensor product with `A` is exact, a class of `B`
is an extension of the structure sheaf by `B`. Its tensor product with `A` is an
extension of `A` by `A ⊗ B`, and it is composed with a class of `A`. The class of
`A` comes first. Modules with local frames of fixed rank satisfy the hypothesis.

This product satisfies `x ∪ δ y = δ (x ∪ y)`, without a sign. The cup product
`moduleCup` differs from it by a sign depending on the two degrees.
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

variable [IsTensorExact A]

variable (A) in
/-- The tensor product with `A` acts on extensions. -/
def extTensorLeft : moduleExt B C q →+ moduleExt (moduleTensor A B) (moduleTensor A C) q :=
  (moduleTensorLeft A).mapExtAddHom B C q

theorem extTensorLeft_comp {D : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (y : moduleExt B C p) (z : moduleExt C D q) (h : p + q = n) :
    extTensorLeft A (y.comp z h) = (extTensorLeft A y).comp (extTensorLeft A z) h :=
  Ext.mapExactFunctor_comp (moduleTensorLeft A) y z h

theorem extTensorLeft_mk₀ (g : B ⟶ C) :
    extTensorLeft A (Ext.mk₀ g) = Ext.mk₀ (moduleTensorMap (𝟙 A) g) :=
  Ext.mapExactFunctor_mk₀ (moduleTensorLeft A) g

theorem extTensorLeft_extClass
    {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))} (hS : S.ShortExact) :
    extTensorLeft A hS.extClass = (hS.map_of_exact (moduleTensorLeft A)).extClass :=
  Ext.mapExactFunctor_extClass (moduleTensorLeft A) hS

variable (A) in
/-- Tensor product of `A` with an extension of the structure sheaf by `B`. -/
def tensorExt : moduleExt (unitModule E M) B q →+ moduleExt A (moduleTensor A B) q :=
  (Ext.precomp (Ext.mk₀ (moduleTensorUnit A).inv) (moduleTensor A B) (zero_add q)).comp
    (extTensorLeft A)

/-- The biadditive map underlying `moduleYonedaCup`. -/
def yonedaCupHom (h : p + q = n) :
    moduleCohomology A p →+ moduleCohomology B q →+ moduleCohomology (moduleTensor A B) n :=
  AddMonoidHom.mk' (fun x ↦ ((moduleCohomologyComp h x).comp moduleExt.toAdditive).comp
      ((tensorExt A).comp (moduleExtEquiv B q).symm.toAddMonoidHom))
    fun x x' ↦ AddMonoidHom.ext fun y ↦ by
      change moduleCohomologyComp h (x + x') _ = _
      rw [map_add]
      rfl

private theorem yonedaCupHom_ext (h : p + q = n) (x : moduleCohomology A p)
    (y : moduleExt (unitModule E M) B q) :
    yonedaCupHom h x (extToCohomology y) = moduleCohomologyComp h x (tensorExt A y).toAdditive :=
  congrArg (fun z ↦ moduleCohomologyComp h x (tensorExt A z).toAdditive)
    ((moduleExtEquiv B q).symm_apply_apply y)

theorem tensorExt_comp {D : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (y : moduleExt (unitModule E M) B p) (z : moduleExt B D q) (h : p + q = n) :
    tensorExt A (y.comp z h) = (tensorExt A y).comp (extTensorLeft A z) h :=
  (congrArg (fun w ↦ (Ext.mk₀ (moduleTensorUnit A).inv).comp w (zero_add n))
    (extTensorLeft_comp y z h)).trans (Ext.comp_assoc _ _ _ (zero_add p) h (by omega)).symm

theorem tensorExt_map (g : B ⟶ C) (y : moduleExt (unitModule E M) B q) :
    tensorExt A (y.comp (Ext.mk₀ g) (add_zero q)) =
      (tensorExt A y).comp (Ext.mk₀ (moduleTensorMap (𝟙 A) g)) (add_zero q) := by
  rw [tensorExt_comp,extTensorLeft_mk₀]

/-- The product is natural in the second factor. -/
private theorem yonedaCupHom_map_right (h : p + q = n) (x : moduleCohomology A p) (g : B ⟶ C)
    (y : moduleCohomology B q) : yonedaCupHom h x (moduleCohomologyMap q g y) =
      moduleCohomologyMap n (moduleTensorMap (𝟙 A) g) (yonedaCupHom h x y) := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  rw [← extToCohomology_map,yonedaCupHom_ext,yonedaCupHom_ext,tensorExt_map,moduleCohomologyComp_mk₀]

/-- The product is natural in the first factor. -/
private theorem yonedaCupHom_map_left {A' : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    [IsTensorExact A'] (h : p + q = n) (f : A ⟶ A') (x : moduleCohomology A p)
    (y : moduleCohomology B q) : yonedaCupHom h (moduleCohomologyMap p f x) y =
      moduleCohomologyMap n (moduleTensorMap f (𝟙 B)) (yonedaCupHom h x y) := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  rw [yonedaCupHom_ext,yonedaCupHom_ext,moduleCohomologyComp_map,← moduleCohomologyComp_mk₀]
  refine congrArg (fun z ↦ moduleCohomologyComp h x (moduleExt.toAdditive z)) ?_
  have hu : f ≫ (moduleTensorUnit A').inv =
      (moduleTensorUnit A).inv ≫ moduleTensorMap f (𝟙 (unitModule E M)) := by
    rw [Iso.comp_inv_eq,Category.assoc,moduleTensorUnit_natural,Iso.inv_hom_id_assoc]
  have hn := Ext.mapExactFunctor_comp_mk₀_natTransApp y (moduleTensorLeftMap f)
  let z := extTensorLeft A' y
  have h₁ : (Ext.mk₀ f).comp (tensorExt A' y) (zero_add q) =
      (Ext.mk₀ (f ≫ (moduleTensorUnit A').inv)).comp z (zero_add q) :=
    Ext.mk₀_comp_mk₀_assoc f (moduleTensorUnit A').inv z
  refine h₁.trans ?_
  rw [hu]
  refine (Ext.mk₀_comp_mk₀_assoc _ _ z).symm.trans ?_
  exact (congrArg (fun z ↦ (Ext.mk₀ (moduleTensorUnit A).inv).comp z (zero_add q)) hn.symm).trans
    (Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)).symm

/-- The product by composition of extensions, with the class of `A` first. It uses only that the tensor
product with `A` is exact, so it does not depend on a choice of frames or rank. -/
def moduleYonedaCup (h : p + q = n) :
    moduleCohomology A p →ₗ[ℂ] moduleCohomology B q →ₗ[ℂ] moduleCohomology (moduleTensor A B) n :=
  LinearMap.mk₂ ℂ (fun x y ↦ yonedaCupHom h x y)
    (fun x x' y ↦ DFunLike.congr_fun (map_add (yonedaCupHom h) x x') y)
    (fun c x y ↦ by
      exact (yonedaCupHom_map_left h (scalarEnd A c) x y).trans (congrArg
        (fun f ↦ moduleCohomologyMap n f (yonedaCupHom h x y)) (moduleTensorMap_scalarEnd_left c)))
    (fun x y y' ↦ map_add (yonedaCupHom h x) y y')
    (fun c x y ↦ by
      exact (yonedaCupHom_map_right h x (scalarEnd B c) y).trans (congrArg
        (fun f ↦ moduleCohomologyMap n f (yonedaCupHom h x y)) (moduleTensorMap_scalarEnd_right c)))

/-- The product of `x` with the class of an extension of the structure sheaf. -/
theorem moduleYonedaCup_ext (h : p + q = n) (x : moduleCohomology A p)
    (y : moduleExt (unitModule E M) B q) : moduleYonedaCup h x (extToCohomology y) =
      moduleCohomologyComp h x (tensorExt A y).toAdditive := yonedaCupHom_ext h x y

/-- Naturality in the first factor. -/
theorem moduleYonedaCup_map_left {A' : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    [IsTensorExact A'] (h : p + q = n) (f : A ⟶ A') (x : moduleCohomology A p)
    (y : moduleCohomology B q) : moduleYonedaCup h (moduleCohomologyMap p f x) y =
      moduleCohomologyMap n (moduleTensorMap f (𝟙 B)) (moduleYonedaCup h x y) := yonedaCupHom_map_left h f x y

/-- Naturality in the second factor. -/
theorem moduleYonedaCup_map_right (h : p + q = n) (x : moduleCohomology A p) (g : B ⟶ C)
    (y : moduleCohomology B q) : moduleYonedaCup h x (moduleCohomologyMap q g y) =
      moduleCohomologyMap n (moduleTensorMap (𝟙 A) g) (moduleYonedaCup h x y) := yonedaCupHom_map_right h x g y

/-- The product commutes with the connecting map of the second factor, without
a sign. The sequence on the right is the tensor product with `A`. -/
theorem moduleYonedaCup_δ_right {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) (h : p + q = n) (x : moduleCohomology A p) (y : moduleCohomology S.X₃ q) :
    moduleYonedaCup (show p + (q + 1) = n + 1 by omega) x (moduleCohomologyδ hS q y) =
      moduleCohomologyδ (hS.map_of_exact (moduleTensorLeft A)) n (moduleYonedaCup h x y) := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  refine (congrArg (moduleYonedaCup _ x) (extToCohomology_δ hS y).symm).trans ?_
  refine (moduleYonedaCup_ext _ x _).trans ?_
  have h₁ : tensorExt A (y.comp hS.extClass rfl) =
      (tensorExt A y).comp (extTensorLeft A hS.extClass) rfl := tensorExt_comp y hS.extClass rfl
  rw [h₁,extTensorLeft_extClass,moduleYonedaCup_ext]
  exact moduleCohomologyComp_extClass (hS.map_of_exact (moduleTensorLeft A)) h x (tensorExt A y)

variable (A) in
omit [IsTensorExact A] in
/-- The product with a global section `b` on the right, `a ↦ a ⊗ b`. -/
def tensorSectionRight (b : onOpen B (⊤ : Opens M)) : A ⟶ moduleTensor A B :=
  ofSections A (fun U ↦ (sectionTensorLinear A B U).flip (restrict B (le_top : U ≤ ⊤) b))
    fun h a ↦ by
      change restrict _ h (sectionTensor a (restrict B le_top b)) =
        sectionTensor (restrict A h a) (restrict B le_top b)
      rw [restrict_sectionTensor,restrict_restrict]

omit [IsTensorExact A] in
theorem tensorSectionRight_app (b : onOpen B (⊤ : Opens M)) {U : Opens M} (a : onOpen A U) :
    (tensorSectionRight A b).val.app (op U) a =
      sectionTensor a (restrict B (le_top : U ≤ ⊤) b) := rfl

/-- The product with a class of degree zero on the right is induced by `a ↦ a ⊗ b`. -/
theorem moduleYonedaCup_zero_right (x : moduleCohomology A p) (y : moduleCohomology B 0) :
    moduleYonedaCup (add_zero p) x y =
      moduleCohomologyMap p (tensorSectionRight A (moduleCohomologyZero B y)) x := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  have h₁ : tensorExt A (Ext.mk₀ f) =
      Ext.mk₀ ((moduleTensorUnit A).inv ≫ moduleTensorMap (𝟙 A) f) :=
    (congrArg (fun z ↦ (Ext.mk₀ (moduleTensorUnit A).inv).comp z (zero_add 0))
      (extTensorLeft_mk₀ f)).trans (Ext.mk₀_comp_mk₀ _ _)
  have h₂ : (moduleTensorUnit A).inv ≫ moduleTensorMap (𝟙 A) f =
      tensorSectionRight A (moduleCohomologyZero B (extToCohomology (Ext.mk₀ f))) := by
    rw [extToCohomology_mk₀]
    ext U a
    refine (moduleTensorMap_sectionTensor (𝟙 A) f a (functionSection 1)).trans ?_
    refine congrArg (sectionTensor a) ?_
    exact ((restrict_app f (le_top : unop U ≤ ⊤) (functionSection 1)).trans
      (congrArg (f.val.app U) (map_one (holomorphicRestrict (E := E) (le_top : unop U ≤ ⊤))))).symm
  rw [moduleYonedaCup_ext,h₁,moduleExt.toAdditive_mk₀,← h₂]
  rfl

/-- The constant one is a unit on the left. -/
theorem moduleYonedaCup_one_left (y : moduleCohomology B q) :
    moduleCohomologyMap q (unitModuleTensor B).hom
      (moduleYonedaCup (zero_add q) (moduleCohomologyOne E M) y) = y := by
  obtain ⟨y,rfl⟩ := exists_extToCohomology y
  have hu : (moduleTensorUnit (unitModule E M)).inv ≫ (unitModuleTensor (unitModule E M)).hom =
      𝟙 _ := by
    rw [Iso.inv_comp_eq,Category.comp_id]
    exact moduleTensor_hom_ext fun U f g ↦ (unitModuleTensor_sectionTensor f g).trans
      ((mul_comm (show HolomorphicFunction E U from f) g).trans
        (moduleTensorUnit_sectionTensor f g).symm)
  have hn : (extTensorLeft (unitModule E M) y).comp (Ext.mk₀ (unitModuleTensor B).hom)
      (add_zero q) = (Ext.mk₀ (unitModuleTensor (unitModule E M)).hom).comp y (zero_add q) :=
    (Ext.mapExactFunctor_comp_mk₀_natTransApp y moduleTensorLeftUnit.hom).trans
      (congrArg (fun z ↦ (Ext.mk₀ (unitModuleTensor (unitModule E M)).hom).comp z (zero_add q))
        (Ext.id_mapExactFunctor y))
  have h₁ : (tensorExt (unitModule E M) y).comp (Ext.mk₀ (unitModuleTensor B).hom)
      (add_zero q) = y := by
    refine (Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)).trans ?_
    refine (congrArg (fun z ↦ (Ext.mk₀ (moduleTensorUnit (unitModule E M)).inv).comp z
      (zero_add q)) hn).trans ?_
    refine (Ext.mk₀_comp_mk₀_assoc _ _ y).trans ?_
    rw [hu,Ext.mk₀_id_comp]
  rw [moduleYonedaCup_ext,← moduleCohomologyComp_mk₀,h₁]
  rfl

end ComplexGeometry
