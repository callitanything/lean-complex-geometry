module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveCohomology
import ComplexGeometry.Divisor.Residual.DivisorFactorSequence
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds
import ComplexGeometry.Sheaf.Cohomology.CohomologySegments

/-!
# Cohomology bounds for a compact divisor on a surface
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

theorem cohomology_divisorModule_of_empty (h : ∀ x, s.val x ≠ 0) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s A) q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology (divisorModule s A) q)) := by
  have z := cohomology_of_finite_stalk_support (A := divisorModule s A) (Set.finite_empty)
    (fun x _ ↦ (isDivisorLine_divisorModule A s).subsingleton (h x))
    (fun _ hx ↦ (notMem_empty _ hx).elim) q
  exact ⟨z.1,fun hq ↦ z.2 (by omega)⟩

namespace IsCompactDivisor

include D d

theorem cohomology (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s A) q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology (divisorModule s A) q)) := by
  refine D.induction (fun _ v ↦ FiniteDimensional ℂ (moduleCohomology (divisorModule v A) q) ∧
    (2 ≤ q → Subsingleton (moduleCohomology (divisorModule v A) q))) ?_ ?_
  · intro μ J v h
    exact cohomology_divisorModule_of_empty A h q
  · intro μ J v j g hv _ hg ih
    have he := (D.normalization j d).isNormalization.cohomology_divisorModule d
      (D.component j).isReduced_reducedSection (((D.component j).reducedLine.homLine J).homLine A) q
    exact cohomology_middle_of_shortExact (shortExact_divisorFactorSequence A hg hv) q he ih

theorem finiteDimensional_cohomology (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s A) q) :=
  (D.cohomology d A q).1

theorem subsingleton_cohomology (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (moduleCohomology (divisorModule s A) q) :=
  (D.cohomology d A q).2 hq

theorem moduleEulerChar_eq :
    moduleEulerChar (divisorModule s A) = moduleIndex01 (divisorModule s A) :=
  moduleEulerChar_eq_index01 (D.subsingleton_cohomology d A)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
