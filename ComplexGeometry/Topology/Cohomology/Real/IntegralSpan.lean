module

public import ComplexGeometry.Topology.Cohomology.Real.Coefficients
import ComplexGeometry.Topology.Cohomology.Real.DivisibleDetection
import ComplexGeometry.Topology.Duality.FourManifold.DualEvaluation
import ComplexGeometry.Algebra.AbelianGroup.IntegralCharacterSystem
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Spanning real-valued singular cohomology by integral classes
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- A single family of integral classes spans all real-valued classes.
The homology group may have torsion. -/
theorem exists_integral_span_real_values
    (X : Type) [TopologicalSpace X] (n : ℕ) [Module.Finite ℤ (IntegralHomology X n)] :
    ∃ v : Fin (finrank ℤ (IntegralHomology X n)) →
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n,
    ∀ a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n,
      ∃ x : Fin (finrank ℤ (IntegralHomology X n)) → ℝ,
        a = ∑ i, toRealValues X n (x i) (v i) := by
  let V := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj integerCoefficients.{0}).obj
    (TopCat.of X)
  obtain ⟨z,hz⟩ := exists_integral_character_system (IntegralHomology X n) ℝ
  let g (i) : V →ₗ[ℤ] ℤ :=
    { toFun := z i
      map_add' := map_add _
      map_smul' := fun a x ↦
        (congrArg (z i) (int_smul_eq_zsmul V.isModule a x)).trans
          ((map_zsmul (z i) a x).trans (int_smul_eq_zsmul _ a _).symm) }
  let f (i) : V ⟶ integerCoefficients.{0} :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp (g i))
  choose v hv using fun i ↦
    singularKronecker_surjective_int (TopCat.of X) integerCoefficients.{0} n (f i)
  refine ⟨v, fun a ↦ ?_⟩
  obtain ⟨c,hc⟩ := hz ((TopCat.of X).singularKronecker ℤ n a).hom.toAddMonoidHom
  refine ⟨fun i ↦ c i 1,?_⟩
  apply injective_singularKronecker_divisible X ℝ n
  rw [map_sum]
  ext u
  rw [ModuleCat.hom_sum,LinearMap.sum_apply]
  refine (hc u).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [kronecker_toRealValues,hv]
  change c i (z i u) = realCoefficient (c i 1) (ULift.up (z i u))
  rw [realCoefficient_apply,← zsmul_eq_mul,← map_zsmul, zsmul_eq_mul,Int.cast_id,mul_one]

end ComplexGeometry.Singular
