module

import ComplexGeometry.Divisor.Reduced.ReducedUnit
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeSymmetry
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Divisor.Component.SupportedWeights
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations

/-!
# Reducedness from the intersection with the reduced support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type u} {κ : Type} {ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {f : K.Hom L}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (A : LineCocycle E X ν)

namespace LineCocycle

namespace IsCompactDivisor

include D d

theorem isReduced_of_degree_self_ge {S : Set X} (hc : D.IsNumericallyConnected d)
    (hr : K.IsReducedSection t S) (hs : ∀ x, s.val x = 0 ↔ x ∈ S)
    (H : IsCompactDivisor t) (h : H.degree d L ≤ H.degree d K) :
    L.IsReducedSection s S := by
  obtain ⟨a,ha⟩ := (hr.dividesSection_iff (t := s)).mpr (fun _ hx ↦ (hs _).mpr hx)
  refine hr.of_mapSections ha ?_
  intro x hx
  have ht : ∃ y, t.val y = 0 := by
    obtain ⟨y,hy⟩ := hc.1
    exact ⟨y,(hr.eq_zero_iff y).mpr ((hs y).mp hy)⟩
  have he := hc.2 t a ha ht ⟨x,hx⟩
  rw [(D.residual ha).degree_comm d H,H.degree_homLine] at he
  omega

theorem degree_zero_of_components (H : IsCompactDivisor t)
    (hs : {x | t.val x = 0} ⊆ {x | s.val x = 0})
    (hz : ∀ i, (D.componentDivisor i).degree d A = 0) :
    H.degree d A = 0 := by
  let := D.finite.fintype
  rw [show H = D.of_subset hs from Subsingleton.elim _ _,D.degree_eq_sum_of_subset d hs]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← D.degree_component i d,hz,mul_zero]

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
