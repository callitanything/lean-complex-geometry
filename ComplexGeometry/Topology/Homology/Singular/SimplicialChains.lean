module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# The free abelian group of integral simplicial chains
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace ComplexGeometry.Singular

universe u

/-- Integral coefficients in the universe of the simplicial set. -/
abbrev integerCoefficients : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

/-- Generator of the chain group corresponding to a simplex. -/
def simplexGenerator (S : SSet.{u}) {n : ℕ} (x : S _⦋n⦌) :
    (S.chainComplex integerCoefficients).X n :=
  (S.ιChainComplex (R := integerCoefficients) x) (ULift.up 1)

/-- Integral chains in the simplicial chain complex are the free
abelian group on the simplices, with the expected generators. -/
theorem exists_chain_equiv (S : SSet.{u}) (n : ℕ) :
    ∃ e : FreeAddCommGroup (S _⦋n⦌) ≃+ (S.chainComplex integerCoefficients).X n,
      ∀ x, e (FreeAddCommGroup.of x) = simplexGenerator S x := by
  classical
  let F : FreeAddCommGroup (S _⦋n⦌) →+ (S.chainComplex integerCoefficients.{max u u_1}).X n :=
    FreeAddCommGroup.lift (simplexGenerator S)
  let Fcat : ModuleCat.of ℤ (ULift.{max u u_1} (FreeAddCommGroup (S _⦋n⦌))) ⟶
      (S.chainComplex integerCoefficients.{max u u_1}).X n :=
    ModuleCat.ofHom {
      toFun := fun x ↦ F x.down
      map_add' := by intro a b; exact F.map_add a.down b.down
      map_smul' := by
        intro r a
        simp only [RingHom.id_apply]
        exact (F.map_zsmul r a.down).trans
          (int_smul_eq_zsmul ((S.chainComplex integerCoefficients.{max u u_1}).X n).isModule r (F a.down)).symm
    }
  let v (x : S _⦋n⦌) : integerCoefficients.{max u u_1} ⟶
      ModuleCat.of ℤ (ULift.{max u u_1} (FreeAddCommGroup (S _⦋n⦌))) :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ _ (ULift.up (FreeAddCommGroup.of x))).comp ULift.moduleEquiv.toLinearMap)
  let Gcat : (S.chainComplex integerCoefficients.{max u u_1}).X n ⟶
      ModuleCat.of ℤ (ULift.{max u u_1} (FreeAddCommGroup (S _⦋n⦌))) :=
    CategoryTheory.Limits.Sigma.desc v
  let G : (S.chainComplex integerCoefficients.{max u u_1}).X n →+ FreeAddCommGroup (S _⦋n⦌) := {
    toFun := fun x ↦ (Gcat x).down
    map_zero' := by simp
    map_add' := by intro a b; simp
  }
  have hgen (x : S _⦋n⦌) : G (simplexGenerator S x) = FreeAddCommGroup.of x := by
    change ((S.ιChainComplex x ≫ Gcat) (ULift.up 1)).down = _
    rw [SSet.ιChainComplex, CategoryTheory.Limits.Sigma.ι_comp_desc]
    rfl
  have hleft : Function.LeftInverse G F := by
    intro a
    induction a using FreeAddCommGroup.induction_on with
    | zero => simp [F]
    | of x => simpa [F] using hgen x
    | add a b ha hb => simp only [map_add, ha, hb]
    | neg a ha => simp only [map_neg, ha]
  have hright : Function.RightInverse G F := by
    have he : Gcat ≫ Fcat = 𝟙 _ := by
      apply S.chainComplex_hom_ext
      intro x
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      have ha : a = a.down • (ULift.up 1 : ULift.{max u u_1} ℤ) := by cases a; apply ULift.ext; simp
      rw [ha]
      simp only [map_zsmul]
      change (a.down • F (G (simplexGenerator S x))) = a.down • simplexGenerator S x
      rw [hgen]
      simp [F]
    intro x
    have hx := congrArg (fun f : (S.chainComplex integerCoefficients.{max u u_1}).X n ⟶
      (S.chainComplex integerCoefficients.{max u u_1}).X n ↦ f x) he
    exact hx
  let e : FreeAddCommGroup (S _⦋n⦌) ≃+ (S.chainComplex integerCoefficients.{max u u_1}).X n :=
    AddEquiv.ofBijective F ⟨hleft.injective, hright.surjective⟩
  refine ⟨e, ?_⟩
  intro x
  exact FreeAddCommGroup.lift_apply_of _ _

/-- The alternating face sum on a generator. -/
theorem simplexGenerator_boundary (S : SSet.{u}) {n : ℕ} (x : S _⦋n + 1⦌) :
    ((S.chainComplex integerCoefficients).d (n + 1) n) (simplexGenerator S x) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • simplexGenerator S (S.δ i x) := by
  change (S.ιChainComplex x ≫ (S.chainComplex integerCoefficients).d (n + 1) n)
    (ULift.up 1) = _
  rw [S.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    simplexGenerator]
  apply Finset.sum_congr rfl
  intro i hi
  change ((-1 : ℤ) ^ i.val • (S.ιChainComplex (R := integerCoefficients) (S.δ i x)).hom.toAddMonoidHom) (ULift.up 1) = _
  exact AddMonoidHom.zsmul_apply _ _ _

end ComplexGeometry.Singular
