module

public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.ProperPencil
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Reduced.ReducedUnion
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Normalization.Euler

/-!
# Two sources of nonnegativity on all curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  {S : Set M} {d : finrank ℂ E = 2}

theorem IsReducedSection.isNefOnCurves_iff (hr : L.IsReducedSection s S)
    (hi : IsIrreducibleAnalyticSubset E S) :
    L.IsNefOnCurves d ↔ 0 ≤ L.intersectionNumber d L := by
  refine ⟨fun h ↦ h.intersection_nonneg hr.dense_nonzero, fun h ↦ ?_⟩
  intro T C hc
  let D := IsCompactDivisor.of_dense hr.dense_nonzero
  by_cases ht : T ⊆ {x | s.val x = 0}
  · rw [show {x | s.val x = 0} = S from Set.ext hr.eq_zero_iff] at ht
    have hT := hr.isAnalyticHypersurface.mem_components_of_irreducible C hc ht
    obtain rfl := Subset.antisymm ht (hT.2 ⟨hi, Subset.rfl⟩ ht)
    obtain ⟨e, _⟩ := C.isReduced_reducedSection.exists_iso hr
    rwa [e.intersectionNumber_right]
  exact intersectionNumber_nonneg d hr.dense_nonzero
    (D.finite_commonZeros_of_irreducible d C.isReduced_reducedSection hc ht)

/-- It suffices that the global sections generate the line away from
finitely many points. No fixed choice of section need work on all curves. -/
theorem isNefOnCurves_of_generated_off_finite (d : finrank ℂ E = 2) {Z : Set M} (hZ : Z.Finite)
    (h : ∀ x ∉ Z, ∃ v : L.sections, v.val x ≠ 0) : L.IsNefOnCurves d := by
  intro S C _
  let D := IsCompactDivisor.of_dense C.isReduced_reducedSection.dense_nonzero
  obtain ⟨v, hv⟩ := D.exists_finite_commonZeros_of_generated d hZ h
  rw [intersectionNumber_comm]
  exact intersectionNumber_nonneg d D.dense hv

theorem isNefOnCurves_of_pencil (d : finrank ℂ E = 2) {u : L.sections}
    (h : (commonZeros s u).Finite) : L.IsNefOnCurves d := by
  apply isNefOnCurves_of_generated_off_finite d h
  intro x hx
  by_cases hs : s.val x = 0
  · exact ⟨u, fun hu ↦ hx ⟨hs, hu⟩⟩
  exact ⟨s, hs⟩

end ComplexGeometry.LineCocycle
