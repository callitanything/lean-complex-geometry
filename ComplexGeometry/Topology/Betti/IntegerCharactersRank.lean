module

import ComplexGeometry.Algebra.AbelianGroup.IntegerDualRank
import ComplexGeometry.Topology.Period.Character.CochainCharacters
public import ComplexGeometry.Topology.Betti.Basic
public import ANNS.ChapterI.SingularCohomology

/-!
# Integral cohomology in degree one when the first Betti number is two
-/

public section

open CategoryTheory

namespace ComplexGeometry

open ANNS.AlgebraicTopology

theorem nonempty_singularCohomology_int_prod_of_betti_two
    (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralHomology X 1)]
    (h : bettiNumber X 1 = 2) :
    Nonempty (SingularCohomology X ℤ 1 ≃+ (ℤ × ℤ)) := by
  have hr : Module.finrank ℤ (IntegralHomology X 1) = 2 := by
    rw [← bettiNumber_toNat X 1, h]
    rfl
  have hc (A : Type) [AddCommGroup A] [m : Module ℤ A] [Module.Finite ℤ A]
      (ha : Module.finrank ℤ A = 2) : Nonempty ((A →+ ℤ) ≃+ (ℤ × ℤ)) := by
    cases Subsingleton.elim (AddCommGroup.toIntModule A) m
    obtain ⟨e⟩ := nonempty_integerDual_equiv_prod A ha
    exact ⟨(addMonoidHomLequivInt (A := A) (B := ℤ) ℤ).toAddEquiv.trans e⟩
  obtain ⟨q⟩ := hc (IntegralHomology X 1) hr
  exact ⟨(Singular.cohomologyOneEquiv X ℤ).trans q⟩

end ComplexGeometry
