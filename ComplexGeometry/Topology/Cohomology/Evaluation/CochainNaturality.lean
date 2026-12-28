module

public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation
public import ANNS.ChapterI.UCTNatural
public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients

/-!
# The singular comparison commutes with pullback and change of coefficients

These identities use the actual morphisms on cochains. In particular they
do not infer equality by evaluating on homology, which could lose torsion.
-/

public section

open CategoryTheory

namespace ComplexGeometry.Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

open ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem singularCohomologyEquiv_pullback (f : C(Y, X)) (n : ℕ)
    (α : (TopCat.of X).singularCohomology integerCoefficients ℤ (ModuleCat.of ℤ A) n) :
    singularCohomologyEquiv Y A n
        ((TopCat.singularCohomologyMap (R := integerCoefficients) (k := ℤ)
          (M := ModuleCat.of ℤ A) (TopCat.ofHom f) n) α) =
      singularPullback A f n (singularCohomologyEquiv X A n α) := by
  let K := integralSingularComplex X
  let J := integralSingularComplex Y
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (K.linearYonedaObj ℤ (ModuleCat.of ℤ A)) n α
  let z := cocycleFunctional K A n φ
  let t := (ANNS.Integral.ChainCohomology.complexCyclesEquiv K A n).symm z
  let c := ANNS.Integral.NonnegativeCohomology.cyclesEquiv
    (integralDifferential (simplices X) A) (differential (simplices X) A)
    (functionEquiv (simplices X) A) (functionEquiv_differential (simplices X) A) n t
  have hc : ordinaryCohomologyEquiv (simplices X) A n
      (ANNS.Integral.NonnegativeCohomology.classOf (differential (simplices X) A)
        (differential_square (simplices X) A) n c) = Submodule.Quotient.mk z := by
    rw [ordinaryCohomologyEquiv, LinearEquiv.trans_apply]
    change (ANNS.Integral.ChainCohomology.complexCohomologyEquiv K A n)
      ((functionCohomologyEquiv (simplices X) A n).symm _) = _
    have ht := ANNS.Integral.NonnegativeCohomology.cohomologyEquiv_classOf
      (integralDifferential (simplices X) A) (integralDifferential_square (simplices X) A)
      (differential (simplices X) A) (differential_square (simplices X) A)
      (functionEquiv (simplices X) A) (functionEquiv_differential (simplices X) A) n t
    change functionCohomologyEquiv (simplices X) A n _ = _ at ht
    rw [← ht, LinearEquiv.symm_apply_apply]
    change (ANNS.Integral.ChainCohomology.complexCohomologyEquiv K A n)
      (ANNS.Integral.NonnegativeCohomology.classOf
        (ANNS.Integral.ChainCohomology.complexDifferential K A)
        (ANNS.Integral.ChainCohomology.complexDifferential_square K A) n t) = _
    rw [ANNS.Integral.ChainCohomology.complexCohomologyEquiv_classOf]
    exact congrArg Submodule.Quotient.mk ((ANNS.Integral.ChainCohomology.complexCyclesEquiv K A n).apply_symm_apply z)
  have hrep : singularCohomologyEquiv X A n ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).homologyπ n φ) =
      ordinaryCohomologyEquiv (simplices X) A n
        (ANNS.Integral.NonnegativeCohomology.classOf (differential (simplices X) A)
          (differential_square (simplices X) A) n c) := by
    rw [hc]
    exact cohomologyEquivQuotient_homologyπ K A n φ
  rw [hrep]
  simp only [singularPullback, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  let v := TopCat.toSSet.map (TopCat.ofHom f)
  let cy := ANNS.Integral.NonnegativeCohomology.cyclesMap
    (differential (simplices X) A) (differential (simplices Y) A)
    (pullback A v) (pullback_differential A v) n c
  let ty := (ANNS.Integral.NonnegativeCohomology.cyclesEquiv
    (integralDifferential (simplices Y) A) (differential (simplices Y) A)
    (functionEquiv (simplices Y) A) (functionEquiv_differential (simplices Y) A) n).symm cy
  have hy : ordinaryCohomologyEquiv (simplices Y) A n
      (ANNS.Integral.NonnegativeCohomology.classOf (differential (simplices Y) A)
        (differential_square (simplices Y) A) n cy) =
      Submodule.Quotient.mk (ANNS.Integral.ChainCohomology.complexCyclesEquiv J A n ty) := by
    rw [ordinaryCohomologyEquiv, LinearEquiv.trans_apply]
    have hty := ANNS.Integral.NonnegativeCohomology.cohomologyEquiv_classOf
      (integralDifferential (simplices Y) A) (integralDifferential_square (simplices Y) A)
      (differential (simplices Y) A) (differential_square (simplices Y) A)
      (functionEquiv (simplices Y) A) (functionEquiv_differential (simplices Y) A) n ty
    change functionCohomologyEquiv (simplices Y) A n _ = _ at hty
    have hty' : ANNS.Integral.NonnegativeCohomology.cyclesEquiv
        (integralDifferential (simplices Y) A) (differential (simplices Y) A)
        (functionEquiv (simplices Y) A) (functionEquiv_differential (simplices Y) A) n ty = cy := by
      exact (ANNS.Integral.NonnegativeCohomology.cyclesEquiv
        (integralDifferential (simplices Y) A) (differential (simplices Y) A)
        (functionEquiv (simplices Y) A) (functionEquiv_differential (simplices Y) A) n).apply_symm_apply cy
    rw [hty'] at hty
    rw [← hty, LinearEquiv.symm_apply_apply]
    change (ANNS.Integral.ChainCohomology.complexCohomologyEquiv J A n)
      (ANNS.Integral.NonnegativeCohomology.classOf
        (ANNS.Integral.ChainCohomology.complexDifferential J A)
        (ANNS.Integral.ChainCohomology.complexDifferential_square J A) n ty) = _
    exact ANNS.Integral.ChainCohomology.complexCohomologyEquiv_classOf J A n ty
  change cohomologyEquivQuotient J A n
    (HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap (R := integerCoefficients)
      (k := ℤ) (M := ModuleCat.of ℤ A) (TopCat.ofHom f)) n
      ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).homologyπ n φ)) =
    ordinaryCohomologyEquiv (simplices Y) A n
      (ANNS.Integral.NonnegativeCohomology.classOf (differential (simplices Y) A)
        (differential_square (simplices Y) A) n cy)
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    cohomologyEquivQuotient_homologyπ, hy]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  rw [cocycleFunctional_apply]
  change _ = (functionEquiv (simplices Y) A n).symm (pullback A v n c.val)
  rw [functionEquiv_symm_pullback]
  have hfun : (functionEquiv (simplices X) A n).symm c.val =
      ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).iCycles n φ).hom := by
    change (functionEquiv (simplices X) A n).symm
      (functionEquiv (simplices X) A n t.val) = _
    rw [LinearEquiv.symm_apply_apply]
    exact cocycleFunctional_apply K A n φ
  rw [hfun, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  have hh := TopCat.singularCochainComplexMap_f_apply (R := integerCoefficients) (k := ℤ)
    (M := ModuleCat.of ℤ A) (TopCat.ofHom f) n ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).iCycles n φ)
  exact congrArg (fun q ↦ q.hom) hh

theorem singularCohomologyEquiv_coeff (g : A →ₗ[ℤ] B) (n : ℕ)
    (α : (TopCat.of X).singularCohomology integerCoefficients ℤ (ModuleCat.of ℤ A) n) :
    singularCohomologyEquiv X B n
        (((TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ
          (ModuleCat.ofHom g) n) α) =
      ordinaryCoefficientMap (simplices X) g n (singularCohomologyEquiv X A n α) := by
  let K := integralSingularComplex X
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (K.linearYonedaObj ℤ (ModuleCat.of ℤ A)) n α
  change cohomologyEquivQuotient K B n
      (HomologicalComplex.homologyMap (K.linearYonedaObjMap ℤ (ModuleCat.ofHom g)) n
        ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).homologyπ n φ)) =
    ordinaryCoefficientMap (simplices X) g n
      (cohomologyEquivQuotient K A n ((K.linearYonedaObj ℤ (ModuleCat.of ℤ A)).homologyπ n φ))
  rw [K.homologyMap_linearYonedaObjMap_homologyπ_apply ℤ,
    cohomologyEquivQuotient_homologyπ, cohomologyEquivQuotient_homologyπ]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  rw [cocycleFunctional_apply]
  change _ = g.comp (cocycleFunctional K A n φ).val
  rw [cocycleFunctional_apply, K.iCycles_cyclesMap_linearYonedaObjMap_apply ℤ]
  rfl

end ComplexGeometry.Singular
