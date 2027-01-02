module

public import ComplexGeometry.Sheaf.Cohomology.Cup.Assoc
import ComplexGeometry.Sheaf.Cohomology.Cup.YonedaConnecting
public import ComplexGeometry.Sheaf.Module.Scalar.Function

/-!
# The cup product with values in the tensor product

The cup product of classes of `A` and `B`, for a module `A` such that the tensor
product with `A` is exact. It is the product by composition of extensions times
`(-1)^(pq)`, for classes of degrees `p` and `q`. With this sign the connecting
maps satisfy the usual rules

`δ x ∪ y = δ (x ∪ y)` and `x ∪ δ y = (-1)^p δ (x ∪ y)`.

The sign occurs only in the definition of `moduleCup`. The comparison with the
product of closed forms is `ANNSComparison.FormSheaf.encodedEquiv_cup`. No
comparison with a product of cochains is proved.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {p q s t u n : ℕ}

variable [IsTensorExact A]

/-- The cup product, with the class of `A` first. It uses only that the tensor
product with `A` is exact, so it does not depend on a choice of frames or rank. -/
def moduleCup (h : p + q = n) :
    moduleCohomology A p →ₗ[ℂ] moduleCohomology B q →ₗ[ℂ] moduleCohomology (moduleTensor A B) n :=
  (-1 : ℂ) ^ (p * q) • moduleYonedaCup h

/-- The cup product and the product by composition of extensions. -/
theorem moduleCup_eq (h : p + q = n) (x : moduleCohomology A p) (y : moduleCohomology B q) :
    moduleCup h x y = (-1 : ℂ) ^ (p * q) • moduleYonedaCup h x y := rfl

/-- Naturality in the first factor. -/
theorem moduleCup_map_left {A' : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    [IsTensorExact A'] (h : p + q = n) (f : A ⟶ A') (x : moduleCohomology A p)
    (y : moduleCohomology B q) : moduleCup h (moduleCohomologyMap p f x) y =
      moduleCohomologyMap n (moduleTensorMap f (𝟙 B)) (moduleCup h x y) := by
  rw [moduleCup_eq,moduleCup_eq,moduleYonedaCup_map_left,map_smul]

/-- Naturality in the second factor. -/
theorem moduleCup_map_right (h : p + q = n) (x : moduleCohomology A p) (g : B ⟶ C)
    (y : moduleCohomology B q) : moduleCup h x (moduleCohomologyMap q g y) =
      moduleCohomologyMap n (moduleTensorMap (𝟙 A) g) (moduleCup h x y) := by
  rw [moduleCup_eq,moduleCup_eq,moduleYonedaCup_map_right,map_smul]

/-- Multiplication of the first factor by a function on the whole space. -/
theorem moduleCup_functionEnd_left (h : p + q = n) (f : HolomorphicFunction E (⊤ : Opens M))
    (x : moduleCohomology A p) (y : moduleCohomology B q) :
    moduleCup h (moduleCohomologyMap p (functionEnd A f) x) y =
      moduleCohomologyMap n (functionEnd (moduleTensor A B) f) (moduleCup h x y) := by
  rw [moduleCup_map_left,moduleTensorMap_functionEnd_left]

/-- Multiplication of the second factor by a function on the whole space. -/
theorem moduleCup_functionEnd_right (h : p + q = n) (f : HolomorphicFunction E (⊤ : Opens M))
    (x : moduleCohomology A p) (y : moduleCohomology B q) :
    moduleCup h x (moduleCohomologyMap q (functionEnd B f) y) =
      moduleCohomologyMap n (functionEnd (moduleTensor A B) f) (moduleCup h x y) := by
  rw [moduleCup_map_right,moduleTensorMap_functionEnd_right]

/-- The product with a class of degree zero on the right is induced by `a ↦ a ⊗ b`. -/
theorem moduleCup_zero_right (x : moduleCohomology A p) (y : moduleCohomology B 0) :
    moduleCup (add_zero p) x y =
      moduleCohomologyMap p (tensorSectionRight A (moduleCohomologyZero B y)) x := by
  rw [moduleCup_eq,mul_zero,pow_zero,one_smul,moduleYonedaCup_zero_right]

/-- In degree zero the product of the classes of sections `a` of `A` and `b` of `B`
is the class of `a ⊗ b`, with `a` on the left. -/
theorem moduleCup_zero (x : moduleCohomology A 0) (y : moduleCohomology B 0) :
    moduleCohomologyZero (moduleTensor A B) (moduleCup (add_zero 0) x y) =
      sectionTensor (moduleCohomologyZero A x) (moduleCohomologyZero B y) := by
  rw [moduleCup_zero_right,moduleCohomologyZero_naturality]
  exact (tensorSectionRight_app _ _).trans (congrArg _ (restrict_self B _))

/-- The constant one is a unit on the right. -/
theorem moduleCup_one_right (x : moduleCohomology A p) :
    moduleCohomologyMap p (moduleTensorUnit A).hom
      (moduleCup (add_zero p) x (moduleCohomologyOne E M)) = x := by
  have h : tensorSectionRight A (moduleCohomologyZero _ (moduleCohomologyOne E M)) ≫
      (moduleTensorUnit A).hom = 𝟙 A := by
    rw [moduleCohomologyOne,AddEquiv.apply_symm_apply]
    ext U a
    refine (moduleTensorUnit_sectionTensor a _).trans ?_
    exact (congrArg (· • a) (map_one (holomorphicRestrict (E := E) (le_top : unop U ≤ ⊤)))).trans
      (one_smul _ a)
  rw [moduleCup_zero_right,← moduleCohomologyMap_comp,h,moduleCohomologyMap_id]

/-- The constant one is a unit on the left. -/
theorem moduleCup_one_left (y : moduleCohomology B q) :
    moduleCohomologyMap q (unitModuleTensor B).hom
      (moduleCup (zero_add q) (moduleCohomologyOne E M) y) = y := by
  rw [moduleCup_eq,zero_mul,pow_zero,one_smul,moduleYonedaCup_one_left]

/-- The connecting map of the first factor, without a sign. The hypothesis on the
middle term follows from the two others and is assumed for convenience. -/
theorem moduleCup_δ_left {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    [IsTensorExact S.X₁] [IsTensorExact S.X₂] [IsTensorExact S.X₃] (hS : S.ShortExact)
    (h : p + q = n) (x : moduleCohomology S.X₃ p) (y : moduleCohomology B q) :
    moduleCup (show p + 1 + q = n + 1 by omega) (moduleCohomologyδ hS p x) y =
      moduleCohomologyδ (shortExact_moduleTensorRight hS B) n (moduleCup h x y) := by
  have hs : (-1 : ℂ) ^ ((p + 1) * q) * (-1 : ℂ) ^ q = (-1 : ℂ) ^ (p * q) := by
    rw [← pow_add,show (p + 1) * q + q = p * q + 2 * q by ring,pow_add,pow_mul (-1 : ℂ) 2]
    norm_num
  rw [moduleCup_eq,moduleCup_eq,moduleYonedaCup_δ_left,map_smul,← hs,mul_smul]
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- The connecting map of the second factor, with the sign of the degree of `x`. -/
theorem moduleCup_δ_right {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) (h : p + q = n) (x : moduleCohomology A p) (y : moduleCohomology S.X₃ q) :
    moduleCup (show p + (q + 1) = n + 1 by omega) x (moduleCohomologyδ hS q y) =
      (-1 : ℂ) ^ p • moduleCohomologyδ (hS.map_of_exact (moduleTensorLeft A)) n
        (moduleCup h x y) := by
  rw [moduleCup_eq,moduleCup_eq,moduleYonedaCup_δ_right hS h,map_smul,smul_smul,← pow_add,
    show p * (q + 1) = p + p * q by ring]

/-- The cup product is associative, without a sign. -/
theorem moduleCup_assoc [IsTensorExact B] (h : p + q = s) (k : s + t = n) (i : q + t = u)
    (j : p + u = n) (x : moduleCohomology A p) (y : moduleCohomology B q)
    (z : moduleCohomology C t) :
    moduleCohomologyMap n (moduleTensorAssoc A B C).hom (moduleCup k (moduleCup h x y) z) =
      moduleCup j x (moduleCup i y z) := by
  subst h i
  let c := moduleYonedaCup (n := n) (show p + (q + t) = n from j) x (moduleYonedaCup rfl y z)
  have hl : moduleCohomologyMap n (moduleTensorAssoc A B C).hom
      (moduleCup k (moduleCup rfl x y) z) =
        ((-1 : ℂ) ^ ((p + q) * t) * (-1 : ℂ) ^ (p * q)) • c := by
    rw [moduleCup_eq,moduleCup_eq,LinearMap.map_smul₂,map_smul,map_smul,
      moduleYonedaCup_assoc rfl k rfl j,smul_smul]
  have hr : moduleCup j x (moduleCup rfl y z) =
      ((-1 : ℂ) ^ (p * (q + t)) * (-1 : ℂ) ^ (q * t)) • c := by
    rw [moduleCup_eq,moduleCup_eq,map_smul,smul_smul]
  rw [hl,hr,← pow_add,← pow_add]
  congr 2
  ring

end ComplexGeometry
