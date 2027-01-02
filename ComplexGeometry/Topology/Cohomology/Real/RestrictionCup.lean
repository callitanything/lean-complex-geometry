module

import ComplexGeometry.Topology.Cohomology.Real.RealChain
public import ComplexGeometry.Topology.Cohomology.Real.Coefficients
import ComplexGeometry.Topology.Cohomology.Real.DivisibleDetection
public import ComplexGeometry.Topology.Cohomology.Real.IntegralValues
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Restriction of real classes to integral chains

A class on real singular chains restricts to a class on integral chains with real values. The
restriction is determined by the values on integral homology and preserves cup products.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.Singular
open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex Limits
open scoped MonoidalCategory TensorProduct Simplicial

attribute [local instance] MonoidalPreadditive.monoidalLinearInt
-- The integral intersection form uses this scalar action on morphisms.
attribute [local instance 3000] Linear.preadditiveIntLinear

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A real cochain on integral chains. -/
private def restrictedCochain (φ : (realChains X).X n ⟶ 𝟙_ (ModuleCat.{0} ℝ)) :
    (chains X).X n ⟶ ModuleCat.of ℤ ℝ :=
  let f : (chains X).X n →+ ℝ :=
    { toFun := fun x ↦ φ (realChain X n x)
      map_zero' := by
        have h := realChain_add (X := X) (n := n) 0 0
        rw [add_zero, left_eq_add] at h
        rw [h]
        exact map_zero φ.hom
      map_add' := fun x y ↦ by
        rw [realChain_add]
        exact map_add φ.hom _ _ }
  ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f
      map_smul' := fun k x ↦ (congrArg f (int_smul_eq_zsmul ((chains X).X n).isModule k x)).trans
        ((map_zsmul f k x).trans (int_smul_eq_zsmul _ k _).symm) }

/-- The chain of a simplex with coefficient one. -/
private theorem realChain_generator (σ : (singularSet X) _⦋n⦌) :
    realChain X n (((singularSet X).ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom (ULift.up 1)) =
      ((singularSet X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℝ)) σ).hom (1 : ℝ) := by
  refine (ConcreteCategory.congr_hom ((TopCat.of X).ιChainComplex_restrictScalarsChainMap_f
    (Int.castRingHom ℝ) realUnit σ) (ULift.up 1)).trans ?_
  change ((singularSet X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℝ)) σ).hom
    (realUnit.hom (ULift.up 1)) = _
  exact congrArg _ realUnit_one

/-- The restriction of a cocycle is a cocycle. -/
private theorem exists_restrictedCocycle (φ : (realCochains X).cycles n) :
    ∃ ψ : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).cycles n,
      ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).iCycles n ψ =
        restrictedCochain ((realCochains X).iCycles n φ) := by
  have h : (realChains X).d (n + 1) n ≫ (realCochains X).iCycles n φ = 0 :=
    (ChainComplex.linearYonedaObj_d_apply n (n + 1) _).symm.trans
      (ConcreteCategory.congr_hom ((realCochains X).iCycles_d n (n + 1)) φ)
  refine ⟨HomologicalComplex.moduleCatCyclesMk _ (restrictedCochain ((realCochains X).iCycles n φ))
    (n + 1) (CochainComplex.next ℕ n) ?_, iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩
  refine (ChainComplex.linearYonedaObj_d_apply n (n + 1) _).trans ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change ((realCochains X).iCycles n φ).hom (realChain X n ((chains X).d (n + 1) n x)) = (0 : ℝ)
  rw [realChain_d]
  exact ConcreteCategory.congr_hom h (realChain X (n + 1) x)

/-- Restriction commutes with the product of cochains. -/
private theorem restrictedCochain_cup {p q : ℕ} (h : p + q = n)
    (φ : (realChains X).X p ⟶ 𝟙_ (ModuleCat.{0} ℝ))
    (ψ : (realChains X).X q ⟶ 𝟙_ (ModuleCat.{0} ℝ)) :
    restrictedCochain (((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv).f n ≫
        ChainComplex.tensorCochain (λ_ (ModuleCat.of ℝ ℝ)).hom φ ψ n) =
      ((TopCat.of X).alexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso ℤ).inv).f n ≫
        ChainComplex.tensorCochain realMultiplication (restrictedCochain φ)
          (restrictedCochain ψ) n := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain _ _ _ p q n h]
  have he {A : ModuleCat.{0} ℤ} {f g : integerCoefficients.{0} ⟶ A}
      (h : f.hom (ULift.up 1) = g.hom (ULift.up 1)) : f = g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hx : x = x.down • (ULift.up 1 : ULift.{0} ℤ) := by
      ext
      simp
    rw [hx]
    exact (f.hom.map_smul _ _).trans ((congrArg _ h).trans (g.hom.map_smul _ _).symm)
  refine he ?_
  have hl := ConcreteCategory.congr_hom
    (TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain (TopCat.of X)
      (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h φ ψ σ) (1 : ℝ)
  have h₁ := realChain_generator (X := X)
    ((singularSet X).map (SimplexCategory.subinterval 0 p (by omega)).op σ)
  have h₂ := realChain_generator (X := X)
    ((singularSet X).map (SimplexCategory.subinterval p q (by omega)).op σ)
  have hu : (ModuleCat.uliftTensorSelfIso ℤ).inv (ULift.up 1 : ULift.{0} ℤ) =
      (ULift.up 1 : ULift.{0} ℤ) ⊗ₜ[ℤ] (ULift.up 1 : ULift.{0} ℤ) := by
    have h := ConcreteCategory.congr_hom (ModuleCat.uliftTensorSelfIso.{0} ℤ).hom_inv_id
      ((ULift.up 1 : ULift.{0} ℤ) ⊗ₜ[ℤ] (ULift.up 1 : ULift.{0} ℤ))
    refine Eq.trans (congrArg _ ?_) h
    exact ((ModuleCat.uliftTensorSelfIso_hom_tmul ℤ _ _).trans (by simp)).symm
  have hr : ((((singularSet X).ιChainComplex (R := integerCoefficients.{0})
        ((singularSet X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫
          restrictedCochain φ) ⊗ₘ
        ((singularSet X).ιChainComplex (R := integerCoefficients.{0})
          ((singularSet X).map (SimplexCategory.subinterval p q (by omega)).op σ) ≫
            restrictedCochain ψ)) ≫ realMultiplication).hom
        ((ULift.up 1 : ULift.{0} ℤ) ⊗ₜ[ℤ] (ULift.up 1 : ULift.{0} ℤ)) =
      φ.hom (realChain X p (((singularSet X).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        ((singularSet X).map (SimplexCategory.subinterval 0 p (by omega)).op σ)).hom
          (ULift.up 1))) *
      ψ.hom (realChain X q (((singularSet X).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        ((singularSet X).map (SimplexCategory.subinterval p q (by omega)).op σ)).hom
          (ULift.up 1))) := rfl
  refine Eq.trans ?_ ((congrArg _ hu).trans hr).symm
  rw [h₁, h₂]
  exact (congrArg (((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv).f n ≫
    ChainComplex.tensorCochain (λ_ (ModuleCat.of ℝ ℝ)).hom φ ψ n).hom
      (realChain_generator σ)).trans hl

/-- The values of the class of the restriction of a cocycle. -/
private theorem kronecker_restrictedCocycle (φ : (realCochains X).cycles n)
    (ψ : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).cycles n)
    (h : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).iCycles n ψ =
      restrictedCochain ((realCochains X).iCycles n φ)) (c : IntegralHomology X n) :
    ((TopCat.of X).singularKronecker ℤ n
      (((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).homologyπ n ψ)).hom c =
        realValues X n ((realCochains X).homologyπ n φ) c := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (chains X) n c
  refine Eq.trans ?_ (realValues_homologyπ φ z).symm
  rw [TopCat.singularKronecker_def]
  have hk := ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_homologyπ (k := ℤ)
    (X := chains X) (Y := ModuleCat.of ℤ ℝ) n ψ) z
  refine Eq.trans hk ?_
  exact congrArg (fun g : (chains X).X n ⟶ ModuleCat.of ℤ ℝ ↦ g.hom ((chains X).iCycles n z)) h

/-- The restriction of a real class to integral chains is characterized by its values. -/
theorem exists_restriction (a : RealCohomology X n) :
    ∃ b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n,
      ∀ c : IntegralHomology X n,
        ((TopCat.of X).singularKronecker ℤ n b).hom c = realValues X n a c := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (realCochains X) n a
  obtain ⟨ψ, hψ⟩ := exists_restrictedCocycle φ
  exact ⟨_, kronecker_restrictedCocycle φ ψ hψ⟩

/-- Restriction of a real class to integral chains. -/
def restriction (a : RealCohomology X n) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n :=
  (exists_restriction a).choose

/-- The restriction has the same values on integral homology. -/
theorem kronecker_restriction (a : RealCohomology X n) (c : IntegralHomology X n) :
    ((TopCat.of X).singularKronecker ℤ n (restriction a)).hom c = realValues X n a c :=
  (exists_restriction a).choose_spec c

/-- A class on integral chains with real values is determined by its values. -/
theorem eq_of_kronecker
    {b b' : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n}
    (h : ∀ c : IntegralHomology X n, ((TopCat.of X).singularKronecker ℤ n b).hom c =
      ((TopCat.of X).singularKronecker ℤ n b').hom c) : b = b' :=
  injective_singularKronecker_divisible X ℝ n (ModuleCat.hom_ext (LinearMap.ext h))

/-- **Restriction preserves cup products.** -/
theorem restriction_cup {p q : ℕ} (h : p + q = n) (a : RealCohomology X p)
    (b : RealCohomology X q) :
    restriction ((TopCat.of X).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv
        (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h a b) =
      (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv realMultiplication p q n h
        (restriction a) (restriction b) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (realCochains X) p a
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (realCochains X) q b
  obtain ⟨φ', hφ⟩ := exists_restrictedCocycle φ
  obtain ⟨ψ', hψ⟩ := exists_restrictedCocycle ψ
  have hr {k : ℕ} (u : (realCochains X).cycles k)
      (v : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).cycles k)
      (hv : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).iCycles k v =
        restrictedCochain ((realCochains X).iCycles k u)) :
      restriction ((realCochains X).homologyπ k u) =
        ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℝ)).homologyπ k v :=
    eq_of_kronecker fun c ↦ (kronecker_restriction _ c).trans
      (kronecker_restrictedCocycle u v hv c).symm
  rw [hr φ φ' hφ, hr ψ ψ' hψ, TauCeti.singularCup_def, TauCeti.singularCup_def]
  refine (congrArg restriction (ChainComplex.cup_homologyπ _ _ p q n h φ ψ)).trans
    (Eq.trans ?_ (ChainComplex.cup_homologyπ _ _ p q n h φ' ψ').symm)
  refine hr _ _ ?_
  refine (ChainComplex.iCycles_cupCycles _ _ p q n h φ' ψ').trans ?_
  refine (congrArg₂ (fun u v ↦ ChainComplex.cupCochain ℤ _ realMultiplication p q n h u v)
    hφ hψ).trans ?_
  refine (ChainComplex.cupCochain_apply _ _ p q n h _ _).trans ?_
  refine (restrictedCochain_cup h _ _).symm.trans (congrArg restrictedCochain ?_)
  exact ((ChainComplex.iCycles_cupCycles _ _ p q n h φ ψ).trans
    (ChainComplex.cupCochain_apply _ _ p q n h _ _)).symm

end ComplexGeometry.Singular
