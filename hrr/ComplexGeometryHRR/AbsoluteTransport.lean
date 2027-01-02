module

public import ComplexGeometryHRR.IntegerRelative
public import ComplexGeometry.Topology.Cohomology.Linear.CohomologyLinearMap
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups

@[expose] public section

open CategoryTheory AtiyahSinger ComplexGeometry.Singular
namespace IndexInterop
noncomputable section
variable {X : Type} [TopologicalSpace X] (n : ℕ)

theorem absolute_transport (x : (TopCat.of X).singularCohomology
    (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n) :
    (integerAbs Linear.preadditiveIntLinear X n).hom x =
      (integralEvaluationEquiv X n).symm x := rfl

theorem absolute_forget (x : (TopCat.of X).singularCohomology
    (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n) :
    (integerAbs Linear.preadditiveIntLinear X n).hom x = x := rfl

end
end IndexInterop
