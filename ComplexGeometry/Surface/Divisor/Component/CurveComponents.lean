module

public import ComplexGeometry.Surface.Divisor.Tree.ReducedUnionGenus
public import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
public import ComplexGeometry.Surface.Normalization.IrreducibleGenus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
public import ComplexGeometry.Surface.Resolution.SingularCurvePoints
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Intersections of distinct irreducible components of a compact reduced curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (A B : ↥(analyticComponents E S))

omit [T2Space X] in
include h in
theorem finite_components : (analyticComponents E S).Finite :=
  h.finite_analyticComponents h.isAnalyticSubset.isClosed.isCompact

omit [CompactSpace X] [T2Space X] in
include h in
theorem iUnion_components : (⋃ C : ↥(analyticComponents E S), C.val) = S := by
  rw [iUnion_subtype]
  exact h.iUnion_analyticComponents

include d h in
theorem finite_inter_components (hne : A ≠ B) : (A.val ∩ B.val).Finite := by
  apply (h.finite_singular d).subset
  intro x hx
  exact ⟨A.property.1.2 hx.1,fun hr ↦ hne (Subtype.ext
    (h.eq_component_of_regular A.property B.property hr hx.1 hx.2))⟩

include d h in
theorem finite_inter_iUnion (F : Finset ↥(analyticComponents E S)) (ha : A ∉ F) :
    (A.val ∩ ⋃ C ∈ F, C.val).Finite := by
  rw [inter_iUnion₂]
  exact F.finite_toSet.biUnion (fun C hc ↦
    h.finite_inter_components d A C (fun e ↦ ha (e.symm ▸ hc)))

include d h in
theorem componentsUnion (F : Finset ↥(analyticComponents E S)) :
    IsAnalyticHypersurface E (⋃ C ∈ F, C.val) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact empty E X
  | @insert A F ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h.component A.property).union_of_finite d ih (h.finite_inter_iUnion d A F ha)

def componentGenus : ℤ := (h.component A.property).arithmeticGenus

include d in
theorem componentGenus_nonneg : 0 ≤ h.componentGenus A :=
  (h.component A.property).isReduced_reducedSection.arithmeticGenus_nonneg_of_irreducible
    d A.property.1.1

open RiemannSphere
open scoped RiemannSphere

include d in
theorem componentGenus_eq_zero_iff : h.componentGenus A = 0 ↔
    ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = A.val :=
  (h.component A.property).isReduced_reducedSection.arithmeticGenus_eq_zero_iff_rational
    d A.property.1.1

end IsAnalyticHypersurface

end ComplexGeometry
