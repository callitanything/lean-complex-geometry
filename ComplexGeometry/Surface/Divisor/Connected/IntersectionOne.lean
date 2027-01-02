module

import ComplexGeometry.Surface.Divisor.Component.ComponentDegreeSign
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.Divisor.Component.DegreeOneComponent
import ComplexGeometry.Surface.Divisor.Component.DegreeOneDivisor

/-!
# An intersection of degree one with a numerically connected curve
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
  (ha : ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0)
  (hd : D.degree d K = 1)

open scoped RiemannSphere

include ha hd in
theorem exists_unique_meeting_component :
    ∃! U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x = 0 := by
  let H := isDivisorLine_divisorModule K s
  obtain ⟨j,⟨_,hj,ho⟩,_⟩ := D.exists_unique_degree_one_component d H
    (fun k ↦ D.nonneg_multidegree_of_section k d ha)
    ((D.lineDegree_divisorModule d K).trans hd)
  refine ⟨j,(D.pos_multidegree_iff j d ha).mp (hj.symm ▸ zero_lt_one),?_⟩
  intro k hk
  exact Classical.byContradiction fun hne ↦
    ((D.pos_multidegree_iff k d ha).mpr hk).ne (ho k hne).symm

include ha hd in
theorem weight_one_of_meets (hx : ∃ x ∈ C.val, a.val x = 0) :
    D.weight C = 1 ∧ D.multidegree d (isDivisorLine_divisorModule K s) C = 1 ∧
      ∀ j, j ≠ C → D.multidegree d (isDivisorLine_divisorModule K s) j = 0 := by
  obtain ⟨j,⟨hw,hj,ho⟩,_⟩ := D.exists_unique_degree_one_component d
    (isDivisorLine_divisorModule K s) (fun k ↦ D.nonneg_multidegree_of_section k d ha)
    ((D.lineDegree_divisorModule d K).trans hd)
  have he : C = j := Classical.byContradiction fun hne ↦
    ((D.pos_multidegree_iff C d ha).mpr hx).ne (ho C hne).symm
  exact he.symm ▸ ⟨hw,hj,ho⟩

namespace IsNumericallyConnected

variable (hn : D.IsNumericallyConnected d)

include hn ha hd in
theorem finrank_of_degree_one (hx : ∃ x ∈ C.val, a.val x = 0) :
    finrank ℂ (moduleCohomology (divisorModule s K) 0) = 1 ∨
      (finrank ℂ (moduleCohomology (divisorModule s K) 0) = 2 ∧
        ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val) := by
  let H := isDivisorLine_divisorModule K s
  obtain ⟨hw,hj,ho⟩ := D.weight_one_of_meets C d ha hd hx
  have hnp (j) (hne : j ≠ C) : D.multidegree d H j ≤ 0 := (ho j hne).le
  let := finiteDimensional_of_nonpos_away D C d H hn hw hnp
  have hh : Nontrivial (moduleCohomology (divisorModule s K) 0) :=
    ⟨_,0,D.projection_ne_zero C d ha⟩
  have hp : 0 < finrank ℂ (moduleCohomology (divisorModule s K) 0) := finrank_pos_iff.mpr hh
  by_cases he : 1 < finrank ℂ (moduleCohomology (divisorModule s K) 0)
  · exact Or.inr ⟨finrank_eq_two_of_one_lt D C d H hn hw hnp hj he,
      rational_component_of_one_lt_finrank D C d H hn hw hnp hj he⟩
  exact Or.inl (by omega)

include hn hd in
/-- If the component meeting the second curve is not a smooth rational
curve, there is just one section up to scalar on the whole divisor. -/
theorem finrank_eq_one_of_intersection_one (hr : K.IsReducedSection a S)
    (hi : IsIrreducibleAnalyticSubset E S) (h : ¬ S ⊆ {x | s.val x = 0})
    (hx : (C.val ∩ S).Nonempty)
    (hc : ¬ ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val) :
    finrank ℂ (moduleCohomology (divisorModule s K) 0) = 1 := by
  obtain ⟨x,hx,hs⟩ := hx
  have hn' := D.no_common_component_of_irreducible hr hi h
  exact (finrank_of_degree_one D C d hn' hd hn ⟨x,hx,(hr.eq_zero_iff _).mpr hs⟩).resolve_right
    fun h ↦ hc h.2

end IsNumericallyConnected

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
