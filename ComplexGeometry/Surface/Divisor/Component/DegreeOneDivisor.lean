module

import ComplexGeometry.Curve.LinearSeries.DegreeOneImage
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Curve.Degree.DegreeOneZero
import ComplexGeometry.Surface.Divisor.Connected.SingleComponentRestriction

/-!
# Degree-one lines on numerically connected divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

open scoped RiemannSphere

namespace IsNumericallyConnected

variable (hn : D.IsNumericallyConnected d) (hw : D.weight C = 1)
  (hnp : ∀ j, j ≠ C → D.multidegree d H j ≤ 0) (hc : D.multidegree d H C = 1)

include hn hw hnp

theorem finiteDimensional_of_nonpos_away :
    FiniteDimensional ℂ (moduleCohomology A 0) := by
  let := (D.componentLine C d H).finiteDimensional_sections
  exact FiniteDimensional.of_injective _ (injective_componentRestriction D C d H hn hw hnp)

include hc

theorem finrank_eq_two_of_one_lt (hle : 1 < finrank ℂ (moduleCohomology A 0)) :
    finrank ℂ (moduleCohomology A 0) = 2 := by
  let := (D.componentLine C d H).finiteDimensional_sections
  have h := LinearMap.finrank_le_finrank_of_injective
    (injective_componentRestriction D C d H hn hw hnp)
  have hd : (D.componentLine C d H).degree = 1 := hc
  have he := finrank_eq_two_of_degree_one hd (hle.trans_le h)
  omega

/-- A multidegree supported positively at only one simple component can
give a pencil only if that component is a smooth rational curve. -/
theorem rational_component_of_one_lt_finrank (hle : 1 < finrank ℂ (moduleCohomology A 0)) :
    ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val := by
  let Y := D.normalization C d
  have hi := injective_componentRestriction D C d H hn hw hnp
  rw [← Y.isNormalization.range_eq]
  exact H.frames.exists_embeddedRationalCurve_of_degree_one Y.holomorphic
    (fun y ↦ component_zero C (Y.mem y)) hi hc hle

theorem finrank_le_one_of_not_rational
    (hr : ¬ ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val) :
    finrank ℂ (moduleCohomology A 0) ≤ 1 :=
  le_of_not_gt fun h ↦ hr (rational_component_of_one_lt_finrank D C d H hn hw hnp hc h)

end IsNumericallyConnected

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
