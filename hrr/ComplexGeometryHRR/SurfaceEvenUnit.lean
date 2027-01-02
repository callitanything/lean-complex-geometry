module

public import ComplexGeometryHRR.SurfaceDualAlgebra
public import AtiyahSinger.Topology.EvenCohomologyPolynomials
public import AtiyahSinger.Topology.EvenCohomologyRing
public import ComplexGeometry.Analysis.Cauchy.DiscPrimitive
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Regular
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Sheaves.Init

@[expose] public section

/-! The cohomological unit in even degrees, on the original cup products. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
variable (X : Type) [TopologicalSpace X]

theorem evenCup_unit_left (a : singularCohomology ℚ X 4) :
    singularCohomologyEvenCup ℚ X 0 2 (singularCohomologyOne ℚ X) a = a := by
  apply singularEvenCohomologyOf_injective ℚ X 2
  rw [singularEvenCohomologyOf_cup ℚ X 0 2, singularEvenCohomologyOf_one, one_mul]

theorem evenCup_unit_right (a : singularCohomology ℚ X 4) :
    singularCohomologyEvenCup ℚ X 2 0 a (singularCohomologyOne ℚ X) = a := by
  apply singularEvenCohomologyOf_injective ℚ X 2
  rw [singularEvenCohomologyOf_cup ℚ X 2 0, singularEvenCohomologyOf_one, mul_one]

end IndexInterop
