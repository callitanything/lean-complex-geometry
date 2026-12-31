module

public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation
public import ComplexGeometry.Topology.Homology.Singular.RealCoefficients
public import ANNS.ChapterI.UCTSingular

/-!
# Real cohomology classes as functionals on integral homology

A class represented on real chains is determined by its values on integral
classes, and all additive functions occur. No finite generation is needed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex MonoidalCategory Function
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

/-- The cohomology of real singular chains with real values. -/
abbrev RealCohomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- The two integral module structures on the real numbers agree. -/
def realIntegerIso : (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (𝟙_ (ModuleCat.{0} ℝ)) ≅
    ModuleCat.of ℤ ℝ :=
  let G := (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (𝟙_ (ModuleCat.{0} ℝ))
  let e : G ≃ₗ[ℤ] ℝ :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun k x ↦ (zsmul_eq_mul (show ℝ from x) k).symm }
  e.toModuleIso

/-- Restrict a real cochain to integral chains. -/
def realCochainEquiv : RealCohomology X n ≃+ SingularCohomology X ℝ n :=
  ((asIso ((TopCat.of X).restrictScalarsCohomologyMap (Int.castRingHom ℝ)
    realUnit n)).toLinearEquiv.toAddEquiv.trans
      ((TopCat.of X).singularCohomologyValueIso (R := integerCoefficients) ℤ
        realIntegerIso n).toLinearEquiv.toAddEquiv).trans (singularCohomologyEquiv X ℝ n).toAddEquiv

/-- The values of a real class on integral homology. -/
def realValues : RealCohomology X n →ₗ[ℝ] (IntegralHomology X n →+ ℝ) where
  toFun a := (((TopCat.of X).singularKronecker ℝ n a).hom).toAddMonoidHom.comp (realHomologyMap X n)
  map_add' a b := by
    ext c
    simp
  map_smul' r a := by
    ext c
    simp

variable {X n}

theorem realValues_apply (a : RealCohomology X n) (c : IntegralHomology X n) :
    realValues X n a c = ((TopCat.of X).singularKronecker ℝ n a).hom (realHomologyMap X n c) := rfl

/-- Real singular chains. -/
abbrev realChains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (singularSet X).chainComplex (𝟙_ (ModuleCat.{0} ℝ))

/-- Real singular cochains on real chains. -/
abbrev realCochains (X : Type) [TopologicalSpace X] : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  (realChains X).linearYonedaObj ℝ (𝟙_ (ModuleCat.{0} ℝ))

/-- An integral chain with real coefficients. -/
def realChain (X : Type) [TopologicalSpace X] (n : ℕ) (x : (chains X).X n) :
    (realChains X).X n :=
  ((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit).f n x

/-- The value of the class of a cocycle on the class of an integral cycle. -/
theorem realValues_homologyπ (φ : (realCochains X).cycles n) (z : (chains X).cycles n) :
    realValues X n ((realCochains X).homologyπ n φ) ((chains X).homologyπ n z) =
      ((realCochains X).iCycles n φ).hom (realChain X n ((chains X).iCycles n z)) := by
  let ρ := (TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit
  have h₂ := ConcreteCategory.congr_hom ((TopCat.of X).homologyπ_restrictScalarsHomologyMap
    (Int.castRingHom ℝ) realUnit n) z
  let w := (((realChains X).sc n).mapCyclesIso
    (ModuleCat.restrictScalars (Int.castRingHom ℝ))).hom (cyclesMap ρ n z)
  have hw : (realChains X).iCycles n w = ρ.f n ((chains X).iCycles n z) := by
    have h₃ := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles
      ((realChains X).sc n) (ModuleCat.restrictScalars (Int.castRingHom ℝ))) (cyclesMap ρ n z)
    exact h₃.trans (ConcreteCategory.congr_hom (cyclesMap_i ρ n) z)
  have k₂ := TauCeti.ChainComplex.kronecker_homologyπ_homologyπ (k := ℝ)
    (X := realChains X) (Y := 𝟙_ (ModuleCat.{0} ℝ)) n φ w
  change ((TopCat.of X).singularKronecker ℝ n ((realCochains X).homologyπ n φ)).hom
    (realHomologyMap X n ((chains X).homologyπ n z)) = _
  rw [TopCat.singularKronecker_def]
  refine ((congrArg _ h₂).trans k₂).trans ?_
  exact congrArg ((realCochains X).iCycles n φ).hom hw

set_option maxHeartbeats 1000000 in
/-- Restriction of cochains is adjoint to extension of the coefficients of chains. -/
theorem kronecker_realRestriction (a : RealCohomology X n) (c : IntegralHomology X n) :
    ((TopCat.of X).singularKronecker ℤ n ((TopCat.of X).restrictScalarsCohomologyMap
      (Int.castRingHom ℝ) realUnit n a)).hom c = realValues X n a c := by
  let D := (TopCat.of X).singularCochainComplex (𝟙_ (ModuleCat.{0} ℝ)) ℝ (𝟙_ (ModuleCat.{0} ℝ))
  obtain ⟨φ,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D n a
  obtain ⟨z,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (chains X) n c
  have h₁ := ConcreteCategory.congr_hom ((TopCat.of X).map_homologyπ_restrictScalarsCohomologyMap
    (Int.castRingHom ℝ) realUnit n) φ
  have hl := (TopCat.of X).iCycles_cyclesMap_restrictScalarsCochainMap (Int.castRingHom ℝ) realUnit n φ
  have k₁ := TauCeti.ChainComplex.kronecker_homologyπ_homologyπ (k := ℤ) (X := chains X)
    (Y := (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (𝟙_ (ModuleCat.{0} ℝ))) n
    (cyclesMap ((TopCat.of X).restrictScalarsCochainMap (Int.castRingHom ℝ) realUnit) n
      (((D.sc n).mapCyclesIso (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv φ)) z
  refine Eq.trans ?_ (realValues_homologyπ φ z).symm
  rw [TopCat.singularKronecker_def]
  refine (congrArg (fun a ↦ (TauCeti.ChainComplex.kronecker ℤ (chains X) _ n a).hom
    ((chains X).homologyπ n z)) h₁).trans (k₁.trans ?_)
  exact congrArg (fun g : (chains X).X n ⟶ (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj
    (𝟙_ (ModuleCat.{0} ℝ)) ↦ g.hom ((chains X).iCycles n z)) hl

theorem evalSingular_realCochainEquiv (a : RealCohomology X n) (c : IntegralHomology X n) :
    evalSingular X ℝ n (realCochainEquiv X n a) c = realValues X n a c := by
  let b := (TopCat.of X).restrictScalarsCohomologyMap (Int.castRingHom ℝ) realUnit n a
  have h := evaluation_singularCohomologyEquiv ℝ n X
    ((TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ realIntegerIso.hom n b) c
  have hk := ConcreteCategory.congr_hom (TopCat.singularKronecker_coefficient_naturality
    (R := integerCoefficients) (TopCat.of X) ℤ realIntegerIso.hom n b) c
  have he : realCochainEquiv X n a = singularCohomologyEquiv X ℝ n
      ((TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ realIntegerIso.hom n b) :=
    congrArg (singularCohomologyEquiv X ℝ n) (ConcreteCategory.congr_hom
      (TopCat.singularCohomologyValueIso_hom (R := integerCoefficients) (TopCat.of X) ℤ realIntegerIso n) b)
  rw [he]
  exact h.trans (hk.trans (kronecker_realRestriction a c))

variable (X n)

theorem bijective_realValues : Bijective (realValues X n) := by
  have h : ∀ a, (realValues X n a) =
      (singularCohomologyDivisibleEquiv X ℝ n (realCochainEquiv X n a)).toAddMonoidHom :=
    fun a ↦ AddMonoidHom.ext fun c ↦ (evalSingular_realCochainEquiv a c).symm
  have hb := (show Bijective (fun f : IntegralHomology X n →ₗ[ℤ] ℝ ↦ f.toAddMonoidHom) from
    ⟨LinearMap.toAddMonoidHom_injective,fun f ↦ ⟨{ f with map_smul' := fun k x ↦ map_intCast_smul f ℤ ℤ k x },rfl⟩⟩).comp
    ((singularCohomologyDivisibleEquiv X ℝ n).bijective.comp (realCochainEquiv X n).bijective)
  have he : ⇑(realValues X n) = _ := funext h
  rw [he]
  exact hb

/-- Real cohomology in every degree is the space of additive functions on
integral homology. -/
def realValuesEquiv : RealCohomology X n ≃ₗ[ℝ] (IntegralHomology X n →+ ℝ) :=
  LinearEquiv.ofBijective _ (bijective_realValues X n)

end ComplexGeometry
