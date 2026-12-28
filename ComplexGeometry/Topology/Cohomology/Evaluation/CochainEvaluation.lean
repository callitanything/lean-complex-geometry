module

public import ComplexGeometry.Topology.Cohomology.Evaluation.FunctionalCochains
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import ANNS.ChapterI.SingularCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# Compatibility of the two evaluations on integral homology

The quotient map and the categorical Kronecker pairing evaluate
the same functional on the same cycle, including with torsion
coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

open ANNS ANNS.ChainCohomology

universe u

variable (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (A : Type u) [AddCommGroup A] (n : ℕ)

theorem evaluation_cohomologyEquivQuotient (α : (K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).homology n) :
    evaluation K A n (cohomologyEquivQuotient K A n α) =
      (TauCeti.ChainComplex.kronecker ℤ K (ModuleCat.of.{u} ℤ A) n α).hom := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n α
  ext c
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective K n c
  rw [cohomologyEquivQuotient_homologyπ]
  have hk := ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.kronecker_homologyπ (k := ℤ) (X := K)
      (Y := ModuleCat.of.{u} ℤ A) n φ) z
  change ((TauCeti.ChainComplex.kronecker ℤ K (ModuleCat.of.{u} ℤ A) n
    ((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).homologyπ n φ)).hom (K.homologyπ n z)) = _ at hk
  rw [hk]
  simp only [ANNS.ChainCohomology.evaluation, LinearMap.comp_apply, LinearMap.lcomp_apply,
    homologyQuotientEquiv]
  have hh := ConcreteCategory.congr_hom ((K.sc n).π_moduleCatCyclesIso_hom) z
  simp only [ModuleCat.comp_apply] at hh
  change (K.sc n).moduleCatHomologyIso.toLinearEquiv (K.homologyπ n z) = _ at hh
  have he := congrArg (fun q ↦ (DualHomology.iota (M := A) (K.sc n).f.hom (K.sc n).g.hom
    (ANNS.ChainCohomology.boundary_comp K n)
    ((DualHomology.dualToCycles (M := A) (K.sc n).f.hom (K.sc n).g.hom
      (ANNS.ChainCohomology.boundary_comp K n)).range.mkQ (cocycleFunctional K A n φ))) q) hh
  refine he.trans ?_
  have hi := DualHomology.iota_mk_mk (M := A) (K.sc n).f.hom (K.sc n).g.hom
    (ANNS.ChainCohomology.boundary_comp K n) (cocycleFunctional K A n φ)
    ((K.sc n).moduleCatCyclesIso.hom z)
  refine hi.trans ?_
  rw [cocycleFunctional_apply]
  have hz := ConcreteCategory.congr_hom ((K.sc n).moduleCatCyclesIso_hom_i) z
  change ((K.sc n).moduleCatCyclesIso.hom z).val = K.iCycles n z at hz
  exact congrArg (((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).iCycles n φ).hom) hz

open ANNS.AlgebraicTopology

variable (X : Type u) [TopologicalSpace X]

/-- The categorical cohomology of singular cochains as an explicit quotient. -/
def singularCohomologyEquiv (X A : Type u) [TopologicalSpace X] [AddCommGroup A] (n : ℕ) :
    (TopCat.of X).singularCohomology integerCoefficients.{u} ℤ (ModuleCat.of.{u} ℤ A) n ≃ₗ[ℤ]
      SingularCohomology X A n :=
  cohomologyEquivQuotient (integralSingularComplex X) A n

theorem evaluation_singularCohomologyEquiv
    (α : (TopCat.of X).singularCohomology integerCoefficients.{u} ℤ (ModuleCat.of.{u} ℤ A) n) (c : IntegralHomology X n) :
    evaluation (integralSingularComplex X) A n (singularCohomologyEquiv X A n α) c =
      ((TopCat.of X).singularKronecker ℤ n α).hom c := by
  have h := congrArg (fun g ↦ g c) (evaluation_cohomologyEquivQuotient
    (integralSingularComplex X) A n α)
  rw [TopCat.singularKronecker_def]
  exact h

end ComplexGeometry.Singular
