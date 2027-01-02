module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveEuler
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Normalization.TotalDelta
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Divisor.Residual.DivisorFactorSequence
import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds

/-!
# Euler characteristics for a factor and for a single component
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

theorem moduleEulerChar_factor (he : f.mapSections t = s) :
    moduleEulerChar (divisorModule s A) =
      moduleEulerChar (divisorModule t ((K.homLine L).homLine A)) +
      moduleEulerChar (divisorModule (L := K.homLine L) f A) := by
  have h := moduleEulerChar_add_of_cohomology_bounds (shortExact_divisorFactorSequence A he D.dense)
    ((D.first he).cohomology d ((K.homLine L).homLine A))
    ((D.residual he).cohomology d A)
  exact h

theorem moduleEulerChar_component (j : ↥(divisorComponents s)) :
    moduleEulerChar (divisorModule (D.component j).reducedSection A) =
      (D.componentDivisor j).degree d A + 1 - curveGenus (D.normalization j d).Source -
        (D.normalization j d).isNormalization.totalDelta := by
  rw [(D.normalization j d).isNormalization.moduleEulerChar_divisorModule_of_compact_source
    d (D.component j).isReduced_reducedSection,holomorphicEulerChar_curve,D.degree_component]
  rfl

theorem moduleEulerChar_of_empty (h : ∀ x, s.val x ≠ 0) :
    moduleEulerChar (divisorModule s A) = 0 := by
  let := D.finiteDimensional_cohomology d A 0
  have hi (x : X) : Subsingleton (moduleStalk (divisorModule s A) x) :=
    (isDivisorLine_divisorModule A s).subsingleton (h x)
  rw [moduleEulerChar_eq_sum_stalk Set.finite_empty (fun x _ ↦ hi x)]
  exact finsum_eq_zero_of_forall_eq_zero fun x ↦ by
    let := hi x
    simp [finrank_zero_of_subsingleton]

theorem degree_of_empty (h : ∀ x, s.val x ≠ 0) : D.degree d A = 0 := by
  have hx (j : ↥(divisorComponents s)) : False := by
    exact h (D.arc j 0) (component_zero j (D.arc_mem j))
  exact finsum_eq_zero_of_forall_eq_zero fun j ↦ (hx j).elim

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
