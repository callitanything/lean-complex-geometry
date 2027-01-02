module

import ComplexGeometry.Topology.Cohomology.Evaluation.CochainNaturality
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import ANNS.ChapterI.UCTNatural

/-!
# Evaluation of singular cohomology after a map of spaces or coefficients

The homology map on integral chains and pullback in the quotient model
are adjoint for arbitrary abelian coefficient groups.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology ANNS.AlgebraicTopology
open ANNS.Integral.SimplicialCochains

namespace ComplexGeometry

universe u

namespace IntegralHomology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The integral homology map, using the chain coefficients of the fundamental class. -/
abbrev map (f : C(X, Y)) (n : ℕ) : IntegralHomology X n →ₗ[ℤ] IntegralHomology Y n :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj Singular.integerCoefficients.{u}).map
    (TopCat.ofHom f)).hom

@[simp] theorem map_id (n : ℕ) (z : IntegralHomology X n) : map (ContinuousMap.id X) n z = z := by
  exact ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj Singular.integerCoefficients.{u}).map_id
      (TopCat.of X)) z

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (z : IntegralHomology X n) :
    map (g.comp f) n z = map g n (map f n z) := by
  exact ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj Singular.integerCoefficients.{u}).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g)) z

theorem map_one (f : C(X, Y)) (z : FirstHomology X) :
    map f 1 z = FirstHomology.map f z := by
  rfl

end IntegralHomology

namespace Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- Evaluation of a pulled-back class on the original integral cycle. -/
theorem evalSingular_pullback (f : C(X, Y)) (α : SingularCohomology Y A n)
    (z : IntegralHomology X n) :
    evalSingular X A n (singularPullback A f n α) z =
      evalSingular Y A n α (IntegralHomology.map f n z) := by
  let β := (singularCohomologyEquiv Y A n).symm α
  have hn := singularCohomologyEquiv_pullback (A := A) f n β
  have hk := ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (R := Singular.integerCoefficients)
      (M := ModuleCat.of ℤ A) (TopCat.ofHom f) ℤ n β) z
  have hy := evaluation_singularCohomologyEquiv A n Y β (IntegralHomology.map f n z)
  calc
    evalSingular X A n (singularPullback A f n α) z =
      evalSingular X A n (singularCohomologyEquiv X A n
        ((TopCat.singularCohomologyMap (R := Singular.integerCoefficients) (k := ℤ)
          (M := ModuleCat.of ℤ A) (TopCat.ofHom f) n) β)) z := by
            exact congrArg (fun t ↦ evalSingular X A n t z) (by simpa [β] using hn.symm)
    _ = ((TopCat.of X).singularKronecker ℤ n
        ((TopCat.singularCohomologyMap (R := Singular.integerCoefficients) (k := ℤ)
          (M := ModuleCat.of ℤ A) (TopCat.ofHom f) n) β)).hom z := by
            exact evaluation_singularCohomologyEquiv A n X _ z
    _ = ((TopCat.of Y).singularKronecker ℤ n β).hom (IntegralHomology.map f n z) := hk
    _ = evalSingular Y A n α (IntegralHomology.map f n z) := by
      refine hy.symm.trans ?_
      exact congrArg (fun t ↦ evalSingular Y A n t (IntegralHomology.map f n z))
        ((singularCohomologyEquiv Y A n).apply_symm_apply α)

theorem evalSingular_coeff (g : A →ₗ[ℤ] B) (α : SingularCohomology X A n)
    (z : IntegralHomology X n) :
    evalSingular X B n (ordinaryCoefficientMap (simplices X) g n α) z =
      g (evalSingular X A n α z) := by
  let K := integralSingularComplex X
  have h := congrArg (fun u ↦ u (ANNS.ChainCohomology.homologyQuotientEquiv K n z))
    (ANNS.DualHomology.iota_natural (K.sc n).f.hom (K.sc n).g.hom
      (ANNS.ChainCohomology.boundary_comp K n) g α)
  exact h

end Singular

end ComplexGeometry
