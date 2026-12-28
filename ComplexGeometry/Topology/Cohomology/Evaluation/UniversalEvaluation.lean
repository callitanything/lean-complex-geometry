module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology
public import ComplexGeometry.Topology.Period.Character.CochainCharacters
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Evaluation above free integral homology

Use the actual comparison of singular cohomologies, including for finite
coefficient groups. The preceding homology can in particular be zero.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

attribute [local instance 2000] ModuleCat.instLinear

open ANNS.AlgebraicTopology

variable (X : Type) [TopologicalSpace X] (G : Type) [AddCommGroup G] (n : ℕ)

/-- The universal coefficient sequence has zero extension term when the
preceding homology is free. No finiteness condition or divisibility is needed. -/
theorem evalSingular_bijective_of_free [Module.Free ℤ (IntegralHomology X n)] :
    Function.Bijective (evalSingular X G (n+1)) := by
  let : Projective (ModuleCat.of ℤ (IntegralHomology X n)) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (IntegralHomology X n))
  obtain ⟨_, hker, hs⟩ := universal_coefficients X G n
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hs⟩
  rw [← hker]
  apply eq_bot_iff.mpr
  rintro _ ⟨x, rfl⟩
  rw [Abelian.Ext.eq_zero_of_projective x, map_zero]
  exact Submodule.zero_mem _

/-- The canonical evaluation isomorphism in a degree above free homology. -/
def evaluationEquivOfFree [Module.Free ℤ (IntegralHomology X n)] :
    SingularCohomology X G (n+1) ≃ₗ[ℤ] (IntegralHomology X (n+1) →ₗ[ℤ] G) :=
  LinearEquiv.ofBijective (evalSingular X G (n+1)) (evalSingular_bijective_of_free X G n)

/-- Integral comparison, retaining the abelian group of integer-valued functionals. -/
def integralEvaluationEquivOfFree [Module.Free ℤ (IntegralHomology X n)] :
    IntegralCohomology X (n+1) ≃+ (IntegralHomology X (n+1) →ₗ[ℤ] ℤ) :=
  (integralCohomologyEquiv X (n+1)).toAddEquiv.trans (evaluationEquivOfFree X ℤ n).toAddEquiv

theorem integralEvaluationEquivOfFree_apply [Module.Free ℤ (IntegralHomology X n)]
    (α : IntegralCohomology X (n+1)) (u : IntegralHomology X (n+1)) :
    integralEvaluationEquivOfFree X n α u =
      (((TopCat.of X).singularKronecker ℤ (n+1) α).hom u).down := by
  exact eval_integralCohomologyEquiv (n+1) α u

theorem subsingleton_singularCohomology_of_free [Module.Free ℤ (IntegralHomology X n)]
    [Subsingleton (IntegralHomology X (n+1))] :
    Subsingleton (SingularCohomology X G (n+1)) := by
  exact (evalSingular_bijective_of_free X G n).1.subsingleton

theorem subsingleton_integralCohomology_of_free [Module.Free ℤ (IntegralHomology X n)]
    [Subsingleton (IntegralHomology X (n+1))] :
    Subsingleton (IntegralCohomology X (n+1)) := by
  let : Subsingleton (SingularCohomology X ℤ (n+1)) :=
    subsingleton_singularCohomology_of_free X ℤ n
  exact (integralCohomologyEquiv X (n+1)).injective.subsingleton

theorem free_integralCohomology_of_free [Module.Free ℤ (IntegralHomology X n)]
    [Module.Finite ℤ (IntegralHomology X (n+1))] :
    Module.Free ℤ (IntegralCohomology X (n+1)) := by
  let H := IntegralHomology X (n+1)
  let : IsNoetherian ℤ (H →ₗ[ℤ] ℤ) := isNoetherian_linearMap ℤ ℤ H
  let : Module.Finite ℤ (H →ₗ[ℤ] ℤ) := Module.IsNoetherian.finite _ _
  let : Module.IsTorsionFree ℤ (H →ₗ[ℤ] ℤ) := inferInstance
  let : Module.Free ℤ (H →ₗ[ℤ] ℤ) := Module.free_of_finite_type_torsion_free'
  let e := (integralCohomologyEquiv X (n+1)).trans (evaluationEquivOfFree X ℤ n)
  exact Module.Free.of_equiv e.symm

end ComplexGeometry.Singular
