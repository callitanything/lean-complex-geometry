module

public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Normalization.Intersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Compact effective divisors and their irreducible components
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

/-- A compact effective Cartier divisor given by an ambient equation.
The empty divisor is allowed. -/
structure IsCompactDivisor (s : L.sections) : Prop where
  dense : Dense {x | s.val x ≠ 0}
  compact : IsCompact {x | s.val x = 0}

/-- The reduced irreducible components of the support. -/
abbrev divisorComponents (s : L.sections) : Set (Set X) :=
  analyticComponents E {x | s.val x = 0}

namespace IsCompactDivisor

variable (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

include D in
theorem hypersurface : IsAnalyticHypersurface E {x | s.val x = 0} :=
  isAnalyticHypersurface_of_dense_nonzero D.dense

theorem irreducible : IsIrreducibleAnalyticSubset E C.val := C.property.1.1

theorem component_zero (hx : x ∈ C.val) : s.val x = 0 := C.property.1.2 hx

theorem of_dense [CompactSpace X] (h : Dense {y | s.val y ≠ 0}) :
    IsCompactDivisor s := by
  refine ⟨h,?_⟩
  exact (isClosed_equal s 0).isCompact

include D in
theorem first (he : b.mapSections a = s) : IsCompactDivisor a := by
  have hd := (dense_nonzero_factors he D.dense).1
  refine ⟨hd,D.compact.of_isClosed_subset (isClosed_equal a 0) ?_⟩
  exact fun _ hx ↦ zero_of_dividesSection ⟨b,he⟩ hx

include D in
theorem residual (he : b.mapSections a = s) :
    IsCompactDivisor (L := K.homLine L) b := by
  have hd := (dense_nonzero_factors he D.dense).2
  refine ⟨hd,D.compact.of_isClosed_subset (isClosed_equal b 0) ?_⟩
  exact fun _ hx ↦ zero_of_residual he hx

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

include D in
theorem component : IsAnalyticHypersurface E C.val := D.hypersurface.component C.property

include D in
theorem finite : (divisorComponents s).Finite :=
  D.hypersurface.finite_analyticComponents D.compact

include D in
theorem exists_component (h : s.val x = 0) : ∃ j : ↥(divisorComponents s), x ∈ j.val := by
  have hx : x ∈ ⋃ S ∈ divisorComponents s, S := by
    rw [divisorComponents,D.hypersurface.iUnion_analyticComponents]
    exact h
  obtain ⟨T,ht,hx⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨T,ht⟩,hx⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include D in
theorem compact_component : IsCompact C.val :=
  D.compact.of_isClosed_subset C.property.1.1.analytic.isClosed C.property.1.2

variable [T2Space X] (d : finrank ℂ E = 2)

def normalization : CompactNormalization E C.val :=
  ((D.component C).nonempty_compactNormalization d (D.compact_component C)
    C.property.1.1).some

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
