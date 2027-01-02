module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactEulerStep
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Normalization.TotalDelta
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Divisor.Component.SupportedWeights
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness

/-!
# Riemann–Roch for ambient lines restricted to a compact divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type u} {κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {f : K.Hom L}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (A : LineCocycle E X ν)

namespace LineCocycle

namespace IsCompactDivisor

include D d

theorem moduleEulerChar_sub {μ : Type*} (B : LineCocycle E X μ) :
    moduleEulerChar (divisorModule s A) - moduleEulerChar (divisorModule s B) =
      D.degree d A - D.degree d B := by
  refine D.induction (fun _ v ↦ ∀ H : IsCompactDivisor v,
    moduleEulerChar (divisorModule v A) - moduleEulerChar (divisorModule v B) =
      H.degree d A - H.degree d B) ?_ ?_ D
  · intro ρ J v h H
    rw [H.moduleEulerChar_of_empty d A h,H.moduleEulerChar_of_empty d B h,
      H.degree_of_empty d A h,H.degree_of_empty d B h]
  · intro ρ J v j g _ _ he ih H
    have hr := ih (H.residual he)
    have hh := H.degree_decomposition d he A
    rw [H.moduleEulerChar_factor d A he,H.moduleEulerChar_factor d B he,
      D.moduleEulerChar_component d,D.moduleEulerChar_component d,
      hh,H.degree_decomposition d he B]
    have h : H.first he = D.componentDivisor j := Subsingleton.elim _ _
    rw [h]
    simp only [(D.componentDivisor j).degree_homLine]
    omega

theorem moduleEulerChar_sub_structure :
    moduleEulerChar (divisorModule s A) - moduleEulerChar (divisorStructureModule s) =
      D.degree d A := by
  have h := D.moduleEulerChar_sub d A (LineCocycle.trivial E X)
  rw [D.degree_eq_zero_of_trivial d (isTrivial_trivial E X),sub_zero] at h
  exact h

theorem riemannRoch :
    (finrank ℂ (moduleCohomology (divisorModule s A) 0) : ℤ) -
      finrank ℂ (moduleCohomology (divisorModule s A) 1) =
      D.degree d A + 1 - arithmeticGenus s := by
  have he := D.moduleEulerChar_sub_structure d A
  rw [D.moduleEulerChar_eq d,moduleIndex01] at he
  rw [arithmeticGenus]
  omega



end IsCompactDivisor

end LineCocycle

end ComplexGeometry
