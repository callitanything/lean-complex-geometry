module

import ComplexGeometry.Algebra.Character.IntegralMultiple
import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods
import ComplexGeometry.Topology.Period.Character.CochainCharacters

/-!
# Rational classes in degree one have integral multiples when homology is finitely generated
-/

public section

open CategoryTheory

namespace ComplexGeometry

open ANNS.AlgebraicTopology

theorem Singular.exists_integral_multiple (X : Type) [TopologicalSpace X]
    [Module.Finite ℤ (IntegralHomology X 1)] (α : RationalCohomology X 1) :
    ∃ (n : ℕ) (_ : 0 < n) (x : SingularCohomology X ℤ 1),
      Singular.withRationalCoefficients X 1 x = (n : ℚ) • α := by
  let f : IntegralHomology X 1 →+ ℚ :=
    (RationalCohomology.periods X 1 α).toAddMonoidHom.comp
      (IntegralHomology.toRational X 1).toAddMonoidHom
  obtain ⟨n, hn, g, hg⟩ := exists_integral_multiple_of_character f
  let x := (Singular.cohomologyOneEquiv X ℤ).symm g
  refine ⟨n, hn, x, ?_⟩
  apply (RationalCohomology.periods X 1).injective
  apply RationalHomology.ext_on_integral
  intro z
  rw [Singular.withRationalCoefficients_eval]
  have hx : (Singular.cohomologyOneEquiv X ℤ) x = g :=
    (Singular.cohomologyOneEquiv X ℤ).apply_symm_apply g
  have hx' := congrArg (fun t : FirstHomology X →+ ℤ ↦ t z) hx
  rw [Singular.cohomologyOneEquiv_apply] at hx'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change (ANNS.ChainCohomology.evaluation (integralSingularComplex X) ℤ 1 x z : ℚ) = _
  rw [hx']
  exact hg z

end ComplexGeometry
