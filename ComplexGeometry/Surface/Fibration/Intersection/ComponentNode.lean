module

import ComplexGeometry.Surface.Fibration.Intersection.ComponentLocal
import ComplexGeometry.Surface.Divisor.Component.LocalSupport
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# Transverse component intersections as ordinary double points

The reduced support has a node wherever it is locally the union of two
components meeting transversely.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  (s : L.sections) (t : K.sections) (x : X)

/-- Independent section differentials identify the union of their zero sets
with the coordinate axes in a local holomorphic chart. -/
theorem node_of_transverse_section_pair (d : finrank ℂ E = 2)
    (hs : s.val x = 0) (ht : t.val x = 0)
    (htrans : Injective ((sectionDifferential s x).prod (sectionDifferential t x))) :
    IsOrdinaryDoublePointAt E {y | s.val y = 0 ∨ t.val y = 0} x := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  let u (y : X) := (L.coeff s.val (L.indexAt x) y, K.coeff t.val (K.indexAt x) y)
  have hsi := L.mem_sections_iff_at_index.mp s.property x
  have hti := K.mem_sections_iff_at_index.mp t.property x
  refine ⟨u, isLocalDiffeomorphAt_of_injective_pair e hsi hti htrans, ?_, ?_⟩
  · exact Prod.ext ((L.coeff_indexAt _ _).trans hs) ((K.coeff_indexAt _ _).trans ht)
  · filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x),
      (K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)] with y hy hz
    exact or_congr (L.coeff_eq_zero_iff s.val hy).symm (K.coeff_eq_zero_iff t.val hz).symm

variable [T2Space X] [CompactSpace X] {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

omit [T2Space X] [CompactSpace X] in
include d in
/-- A transverse pair is a node of the whole support when no other
component meets a neighborhood of the point. -/
theorem node_of_locally_two_components (i j : ↥(divisorComponents s)) (x : X)
    (hx : x ∈ i.val ∩ j.val)
    (hloc : ∀ᶠ y in 𝓝 x, (s.val y = 0 ↔ y ∈ i.val ∨ y ∈ j.val))
    (htrans : Injective ((sectionDifferential (D.component i).reducedSection x).prod
      (sectionDifferential (D.component j).reducedSection x))) :
    IsOrdinaryDoublePointAt E {y | s.val y = 0} x := by
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  have hsi : si.val x = 0 := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mpr hx.1
  have hsj : sj.val x = 0 := ((D.component j).isReduced_reducedSection.eq_zero_iff x).mpr hx.2
  obtain ⟨u,hu,hu0,huaxes⟩ := node_of_transverse_section_pair si sj x d hsi hsj htrans
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [hloc,huaxes] with y hy ha
  have hcomp : (y ∈ i.val ∨ y ∈ j.val) ↔ si.val y = 0 ∨ sj.val y = 0 :=
    or_congr ((D.component i).isReduced_reducedSection.eq_zero_iff y).symm
      ((D.component j).isReduced_reducedSection.eq_zero_iff y).symm
  exact hy.trans (hcomp.trans ha)

omit [T2Space X] [CompactSpace X] in
include d in
/-- If the support has exactly two components, every transverse point of
intersection is an ordinary double point of the support. -/
theorem node_of_two_components (i j : ↥(divisorComponents s))
    (hcover : ∀ k, k = i ∨ k = j) (x : X) (hx : x ∈ i.val ∩ j.val)
    (htrans : Injective ((sectionDifferential (D.component i).reducedSection x).prod
      (sectionDifferential (D.component j).reducedSection x))) :
    IsOrdinaryDoublePointAt E {y | s.val y = 0} x := by
  apply D.node_of_locally_two_components d i j x hx
  · filter_upwards [D.eventually_support_iff_components_at x] with y hy
    rw [hy]
    constructor
    · rintro ⟨k,_,hk⟩
      rcases hcover k with rfl | rfl
      · exact .inl hk
      · exact .inr hk
    · rintro (hi | hj)
      · exact ⟨i,hx.1,hi⟩
      · exact ⟨j,hx.2,hj⟩
  · exact htrans

omit [T2Space X] [CompactSpace X] in
include d in
/-- For three components, a transverse point on two of them is a node of
the whole support if it does not lie on the third. -/
theorem node_of_three_components_away (i j k : ↥(divisorComponents s))
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) (x : X) (hx : x ∈ i.val ∩ j.val)
    (havoid : x ∉ k.val)
    (htrans : Injective ((sectionDifferential (D.component i).reducedSection x).prod
      (sectionDifferential (D.component j).reducedSection x))) :
    IsOrdinaryDoublePointAt E {y | s.val y = 0} x := by
  apply D.node_of_locally_two_components d i j x hx
  · filter_upwards [D.eventually_support_iff_components_at x] with y hy
    rw [hy]
    constructor
    · rintro ⟨a,ha,hay⟩
      rcases hcover a with rfl | rfl | rfl
      · exact .inl hay
      · exact .inr hay
      · exact (havoid ha).elim
    · rintro (hi | hj)
      · exact ⟨i,hx.1,hi⟩
      · exact ⟨j,hx.2,hj⟩
  · exact htrans

/-- With two components and total intersection two, the support has either
one nontransverse point of local length two or two ordinary double points. -/
theorem two_component_local_alternatives (i j : ↥(divisorComponents s)) (hij : i ≠ j)
    (hcover : ∀ k, k = i ∨ k = j) (htwo : D.componentMatrix d i j = 2) :
    (∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 2 ∧
      ¬ Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x))) ∨
    (∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      IsOrdinaryDoublePointAt E {z | s.val z = 0} x ∧
      IsOrdinaryDoublePointAt E {z | s.val z = 0} y) := by
  classical
  rcases D.component_intersection_two d i j hij htwo with
    ⟨x,hset,hx,hn⟩ | ⟨x,y,hxy,hset,_,_,htransx,htransy⟩
  · exact .inl ⟨x,hset,hx,hn⟩
  · have hx : x ∈ i.val ∩ j.val := by rw [hset]; simp
    have hy : y ∈ i.val ∩ j.val := by rw [hset]; simp
    exact .inr ⟨x,y,hxy,hset,D.node_of_two_components d i j hcover x hx htransx,
      D.node_of_two_components d i j hcover y hy htransy⟩

/-- Three components meeting pairwise once either pass through one point,
or meet at three distinct ordinary double points of the whole support. -/
theorem three_component_local_alternatives (i j k : ↥(divisorComponents s))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k)
    (ha : D.componentMatrix d i j = 1) (hb : D.componentMatrix d i k = 1)
    (hc : D.componentMatrix d j k = 1) :
    ∃ x y z, i.val ∩ j.val = {x} ∧ i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      ((x = y ∧ y = z ∧
          Injective ((sectionDifferential (D.component i).reducedSection x).prod
            (sectionDifferential (D.component j).reducedSection x)) ∧
          Injective ((sectionDifferential (D.component i).reducedSection y).prod
            (sectionDifferential (D.component k).reducedSection y)) ∧
          Injective ((sectionDifferential (D.component j).reducedSection z).prod
            (sectionDifferential (D.component k).reducedSection z))) ∨
        (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          IsOrdinaryDoublePointAt E {q | s.val q = 0} x ∧
          IsOrdinaryDoublePointAt E {q | s.val q = 0} y ∧
          IsOrdinaryDoublePointAt E {q | s.val q = 0} z)) := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,hcase,htx,hty,htz⟩ :=
    D.component_triangle_points d i j k hij hik hjk ha hb hc
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  rcases hcase with hsame | ⟨hxy,hxz,hyz⟩
  · exact .inl ⟨hsame.1,hsame.2,htx,hty,htz⟩
  · have hxm : x ∈ i.val ∩ j.val := by rw [hx]; simp
    have hym : y ∈ i.val ∩ k.val := by rw [hy]; simp
    have hzm : z ∈ j.val ∩ k.val := by rw [hz]; simp
    have hxa : x ∉ k.val := by
      intro h
      have he : x = y := by
        have h' : x ∈ i.val ∩ k.val := ⟨hxm.1,h⟩
        rw [hy] at h'
        simpa using h'
      exact hxy he
    have hya : y ∉ j.val := by
      intro h
      have he : y = x := by
        have h' : y ∈ i.val ∩ j.val := ⟨hym.1,h⟩
        rw [hx] at h'
        simpa using h'
      exact hxy he.symm
    have hza : z ∉ i.val := by
      intro h
      have he : z = x := by
        have h' : z ∈ i.val ∩ j.val := ⟨h,hzm.1⟩
        rw [hx] at h'
        simpa using h'
      exact hxz he.symm
    have hcover' : ∀ a, a = i ∨ a = k ∨ a = j := by
      intro a
      rcases hcover a with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    have hcover'' : ∀ a, a = j ∨ a = k ∨ a = i := by
      intro a
      rcases hcover a with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
    exact .inr ⟨hxy,hxz,hyz,
      D.node_of_three_components_away d i j k hcover x hxm hxa htx,
      D.node_of_three_components_away d i k j hcover' y hym hya hty,
      D.node_of_three_components_away d j k i hcover'' z hzm hza htz⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
