module

public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

/-!
# Functionals on chains given by values on simplices
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits Simplicial SSet

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [Linear ℝ C]
  {A B : SSet.{w}} {T U : C} (m : T ⟶ U)

/-- The functional on chains that has the value `v x` on a simplex `x`. -/
def chainFunctional {n : ℕ} (v : A _⦋n⦌ → ℝ) : (A.chainComplex T).X n ⟶ U :=
  Cofan.IsColimit.desc (A.isColimitChainComplexXCofan T n) fun x ↦ v x • m

/-- The value of the functional on a simplex. -/
theorem ι_chainFunctional {n : ℕ} (v : A _⦋n⦌ → ℝ) (x : A _⦋n⦌) :
    A.ιChainComplex x ≫ chainFunctional m v = v x • m :=
  Cofan.IsColimit.fac _ _ x

/-- On a boundary the functional has the alternating sum of the values on the faces. -/
theorem d_chainFunctional {n : ℕ} (v : A _⦋n⦌ → ℝ) :
    (A.chainComplex T).d (n + 1) n ≫ chainFunctional m v =
      chainFunctional m fun x ↦ ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * v (A.δ j x) := by
  refine chainComplex_hom_ext fun x ↦ ?_
  rw [ι_chainFunctional, ← Category.assoc, ιChainComplex_d, Preadditive.sum_comp, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.zsmul_comp, ι_chainFunctional, mul_smul, ← Int.cast_smul_eq_zsmul ℝ]
  norm_num

theorem map_chainFunctional (f : A ⟶ B) {n : ℕ} (v : B _⦋n⦌ → ℝ) :
    (chainComplexMap f T).f n ≫ chainFunctional m v = chainFunctional m fun x ↦ v (f.app _ x) := by
  refine chainComplex_hom_ext fun x ↦ ?_
  rw [ι_chainComplexMap_f_assoc, ι_chainFunctional, ι_chainFunctional]

theorem chainFunctional_zero {n : ℕ} : chainFunctional (A := A) (T := T) (n := n) m 0 = 0 := by
  refine chainComplex_hom_ext fun x ↦ ?_
  rw [ι_chainFunctional, Pi.zero_apply, zero_smul, comp_zero]

end ComplexGeometry.Singular
