module

public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex

/-!
# The shuffle chain of a pair of simplices

The boundary of the shuffle chain is the signed sum of the shuffle chains of the faces. This is
read off from the fact that the shuffle map is a morphism of chain complexes.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex Simplicial SSet

universe v u w

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
  {K L : SSet.{w}} (R S : C)

/-- The chain of `K ⊗ L` that the shuffle map assigns to a pair of simplices. -/
def shufflePair {p q : ℕ} (n : ℕ) (h : p + q = n) (x : K _⦋p⦌) (y : L _⦋q⦌) :
    R ⊗ S ⟶ ((K ⊗ L).chainComplex (R ⊗ S)).X n :=
  (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
    ιTensorObj (K.chainComplex R) (L.chainComplex S) p q n h ≫ (shuffle K L R S).f n

/-- The boundary of the shuffle chain of two simplices of positive dimension. -/
theorem shufflePair_d_succ_succ {p q : ℕ} (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : K _⦋p + 1⦌) (y : L _⦋q + 1⦌) :
    shufflePair R S (n + 1) h x y ≫ ((K ⊗ L).chainComplex (R ⊗ S)).d (n + 1) n =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • shufflePair R S n (by omega) (K.δ j x) y +
        (-1 : ℤ) ^ (p + 1) • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
          shufflePair R S n (by omega) x (L.δ j y) := by
  have hd : (K.chainComplex R ⊗ L.chainComplex S).d (n + 1) n =
      mapBifunctor.D₁ (K.chainComplex R) (L.chainComplex S) (curriedTensor C)
        (ComplexShape.down ℕ) (n + 1) n + mapBifunctor.D₂ (K.chainComplex R) (L.chainComplex S)
          (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n := mapBifunctor.d_eq ..
  simp only [shufflePair, Category.assoc]
  rw [(shuffle K L R S).comm, hd, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  congr 1
  · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc, ιChainComplex_d,
      sum_tensor, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_tensorHom, Preadditive.zsmul_comp]
  · simp only [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, tensorHom_comp_whiskerLeft_assoc,
      ιChainComplex_d, tensor_sum, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tensorHom_zsmul, Preadditive.zsmul_comp]

/-- The boundary of the shuffle chain of a simplex and a vertex. -/
theorem shufflePair_d_succ_zero {p : ℕ} (n : ℕ) (h : p + 1 + 0 = n + 1)
    (x : K _⦋p + 1⦌) (y : L _⦋0⦌) :
    shufflePair R S (n + 1) h x y ≫ ((K ⊗ L).chainComplex (R ⊗ S)).d (n + 1) n =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • shufflePair R S n (by omega) (K.δ j x) y := by
  have hd : (K.chainComplex R ⊗ L.chainComplex S).d (n + 1) n =
      mapBifunctor.D₁ (K.chainComplex R) (L.chainComplex S) (curriedTensor C)
        (ComplexShape.down ℕ) (n + 1) n + mapBifunctor.D₂ (K.chainComplex R) (L.chainComplex S)
          (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n := mapBifunctor.d_eq ..
  obtain rfl : p = n := by omega
  simp only [shufflePair, Category.assoc]
  rw [(shuffle K L R S).comm, hd, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero, add_zero,
    ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc, ιChainComplex_d,
    sum_tensor, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_tensorHom, Preadditive.zsmul_comp]

/-- The boundary of the shuffle chain of a vertex and a simplex. -/
theorem shufflePair_d_zero_succ {q : ℕ} (n : ℕ) (h : 0 + (q + 1) = n + 1)
    (x : K _⦋0⦌) (y : L _⦋q + 1⦌) :
    shufflePair R S (n + 1) h x y ≫ ((K ⊗ L).chainComplex (R ⊗ S)).d (n + 1) n =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • shufflePair R S n (by omega) x (L.δ j y) := by
  have hd : (K.chainComplex R ⊗ L.chainComplex S).d (n + 1) n =
      mapBifunctor.D₁ (K.chainComplex R) (L.chainComplex S) (curriedTensor C)
        (ComplexShape.down ℕ) (n + 1) n + mapBifunctor.D₂ (K.chainComplex R) (L.chainComplex S)
          (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n := mapBifunctor.d_eq ..
  obtain rfl : q = n := by omega
  simp only [shufflePair, Category.assoc]
  rw [(shuffle K L R S).comm, hd, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero, zero_add]
  simp only [ChainComplex.ιTensorObj_D₂_succ_assoc, Category.assoc,
    tensorHom_comp_whiskerLeft_assoc,
    ιChainComplex_d, tensor_sum, Preadditive.sum_comp, pow_zero, one_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tensorHom_zsmul, Preadditive.zsmul_comp]

/-- The shuffle chain is natural in both simplicial sets. -/
theorem shufflePair_map {K' L' : SSet.{w}} (f : K ⟶ K') (g : L ⟶ L') {p q : ℕ} (n : ℕ)
    (h : p + q = n) (x : K _⦋p⦌) (y : L _⦋q⦌) :
    shufflePair R S n h x y ≫ (chainComplexMap (f ⊗ₘ g) (R ⊗ S)).f n =
      shufflePair R S n h (f.app _ x) (g.app _ y) := by
  simp only [shufflePair, ιChainComplex_tensorHom_ιChainComplex_shuffle_f, Category.assoc,
    chainComplexMap_f_comp, tensorHom_comp_tensorHom, yonedaEquiv_symm_comp]

end ComplexGeometry.Singular
