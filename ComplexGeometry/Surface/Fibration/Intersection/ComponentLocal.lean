module

public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.Intersection.Length.Euler
public import ComplexGeometry.Surface.Intersection.Local.TransverseLength

/-!
# Local intersections of components of a compact divisor

A total intersection of one or two determines the possible local lengths.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

private theorem positive_sum_card_le {α : Type*} (s : Finset α) (m : α → ℕ)
    (hm : ∀ x ∈ s, 0 < m x) : s.card ≤ ∑ x ∈ s, m x := by
  calc
    s.card = ∑ _x ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ s, m x := Finset.sum_le_sum (fun x hx ↦ hm x hx)

private theorem positive_sum_one {α : Type*} (s : Finset α) (m : α → ℕ)
    (hm : ∀ x ∈ s, 0 < m x) (hs : ∑ x ∈ s, m x = 1) :
    ∃ x, s = {x} ∧ m x = 1 := by
  classical
  have hc := positive_sum_card_le s m hm
  have hp : 0 < s.card := by
    by_contra h
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at hs
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  refine ⟨x,hx,?_⟩
  simpa [hx] using hs

private theorem positive_sum_two {α : Type*} [DecidableEq α] (s : Finset α) (m : α → ℕ)
    (hm : ∀ x ∈ s, 0 < m x) (hs : ∑ x ∈ s, m x = 2) :
    (∃ x, s = {x} ∧ m x = 2) ∨
      ∃ x y, x ≠ y ∧ s = {x,y} ∧ m x = 1 ∧ m y = 1 := by
  classical
  have hc := positive_sum_card_le s m hm
  have hp : 0 < s.card := by
    by_contra h
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at hs
  by_cases hone : s.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hone
    exact .inl ⟨x,hx,by simpa [hx] using hs⟩
  · obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
    have hx : 0 < m x := hm x (by simp [hset])
    have hy : 0 < m y := hm y (by simp [hset])
    have he : m x + m y = 2 := by simpa [hset,hxy] using hs
    exact .inr ⟨x,y,hxy,hset,by omega,by omega⟩

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

omit [CompactSpace X] in
/-- The component intersection is the finite sum over their common points. -/
theorem componentMatrix_eq_sum_common (i j : ↥(divisorComponents s)) (hij : i ≠ j) :
    let hf := D.finite_inter_components i d j hij
    D.componentMatrix d i j = ∑ x ∈ hf.toFinset,
      (localIntersection (D.component i).reducedSection (D.component j).reducedSection x : ℤ) := by
  classical
  dsimp only
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  have hf : (commonZeros si sj).Finite := by
    rw [(D.component i).commonZeros_reducedSection (D.component j)]
    exact D.finite_inter_components i d j hij
  rw [D.componentMatrix_eq_sum d i j hij]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Finset.mem_coe,Set.Finite.mem_toFinset]
  by_contra h
  rw [← (D.component i).commonZeros_reducedSection (D.component j)] at h
  apply hx
  change (localIntersection si sj x : ℤ) = 0
  rw [localIntersection_eq_zero si sj x h]
  rfl

/-- The local lengths are positive and sum to the intersection number. -/
theorem component_local_sum (i j : ↥(divisorComponents s)) (hij : i ≠ j)
    (n : ℕ) (hn : D.componentMatrix d i j = n) :
    let hf := D.finite_inter_components i d j hij
    (∑ x ∈ hf.toFinset,
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x) = n ∧
    ∀ x ∈ hf.toFinset,
      0 < localIntersection (D.component i).reducedSection (D.component j).reducedSection x := by
  classical
  dsimp only
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  let hf := D.finite_inter_components i d j hij
  have hsum : (∑ x ∈ hf.toFinset, (localIntersection si sj x : ℤ)) = (n : ℤ) := by
    rw [← D.componentMatrix_eq_sum_common d i j hij, hn]
  constructor
  · exact_mod_cast hsum
  · intro x hx
    have hfinite : (commonZeros si sj).Finite := by
      rw [(D.component i).commonZeros_reducedSection (D.component j)]
      exact hf
    let := finiteDimensional_intersectionAlgebra x hfinite
    apply (localIntersection_pos_iff si sj x).mpr
    rw [(D.component i).commonZeros_reducedSection (D.component j)]
    exact hf.mem_toFinset.mp hx

/-- A total intersection of one is one transverse intersection point. -/
theorem component_intersection_one (i j : ↥(divisorComponents s)) (hij : i ≠ j)
    (h : D.componentMatrix d i j = 1) :
    ∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x)) := by
  classical
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  let hf := D.finite_inter_components i d j hij
  have hsum := D.component_local_sum d i j hij 1 h
  obtain ⟨x,hset,hx⟩ := positive_sum_one hf.toFinset (localIntersection si sj) hsum.2 hsum.1
  have hset' : i.val ∩ j.val = {x} := by
    calc
      i.val ∩ j.val = ↑hf.toFinset := hf.coe_toFinset.symm
      _ = {x} := by simpa using congrArg (fun t : Finset X ↦ (t : Set X)) hset
  have hmem : x ∈ i.val ∩ j.val := by rw [hset']; simp
  have hsi : si.val x = 0 := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mpr hmem.1
  have hsj : sj.val x = 0 := ((D.component j).isReduced_reducedSection.eq_zero_iff x).mpr hmem.2
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  exact ⟨x,hset',hx,(localIntersection_eq_one_iff e hsi hsj).mp hx⟩

/-- A total intersection of two is either one point of length two or two
transverse points of length one. -/
theorem component_intersection_two (i j : ↥(divisorComponents s)) (hij : i ≠ j)
    (h : D.componentMatrix d i j = 2) :
    (∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 2 ∧
      ¬ Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x))) ∨
    (∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection y = 1 ∧
      Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x)) ∧
      Injective ((sectionDifferential (D.component i).reducedSection y).prod
        (sectionDifferential (D.component j).reducedSection y))) := by
  classical
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  let hf := D.finite_inter_components i d j hij
  have hsum := D.component_local_sum d i j hij 2 h
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  have htrans (x : X) (hx : x ∈ i.val ∩ j.val) :
      localIntersection si sj x = 1 ↔
      Injective ((sectionDifferential si x).prod (sectionDifferential sj x)) := by
    have hsi : si.val x = 0 := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mpr hx.1
    have hsj : sj.val x = 0 := ((D.component j).isReduced_reducedSection.eq_zero_iff x).mpr hx.2
    exact localIntersection_eq_one_iff e hsi hsj
  rcases positive_sum_two hf.toFinset (localIntersection si sj) hsum.2 hsum.1 with
    ⟨x,hset,hx⟩ | ⟨x,y,hxy,hset,hx,hy⟩
  · have hset' : i.val ∩ j.val = {x} := by
      calc
        i.val ∩ j.val = ↑hf.toFinset := hf.coe_toFinset.symm
        _ = {x} := by simpa using congrArg (fun t : Finset X ↦ (t : Set X)) hset
    have hmem : x ∈ i.val ∩ j.val := by rw [hset']; simp
    refine .inl ⟨x,hset',hx,?_⟩
    intro ht
    have h1 := (htrans x hmem).mpr ht
    omega
  · have hset' : i.val ∩ j.val = {x,y} := by
      calc
        i.val ∩ j.val = ↑hf.toFinset := hf.coe_toFinset.symm
        _ = {x,y} := by simpa using congrArg (fun t : Finset X ↦ (t : Set X)) hset
    have hmemx : x ∈ i.val ∩ j.val := by rw [hset']; simp
    have hmemy : y ∈ i.val ∩ j.val := by rw [hset']; simp
    exact .inr ⟨x,y,hxy,hset',hx,hy,(htrans x hmemx).mp hx,(htrans y hmemy).mp hy⟩

/-- If three pairs of components have intersection number one, their three
transverse intersection points either coincide or are pairwise distinct. -/
theorem component_triangle_points (i j k : ↥(divisorComponents s))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : D.componentMatrix d i j = 1) (hb : D.componentMatrix d i k = 1)
    (hc : D.componentMatrix d j k = 1) :
    ∃ x y z,
      i.val ∩ j.val = {x} ∧ i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      ((x = y ∧ y = z) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z)) ∧
      Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x)) ∧
      Injective ((sectionDifferential (D.component i).reducedSection y).prod
        (sectionDifferential (D.component k).reducedSection y)) ∧
      Injective ((sectionDifferential (D.component j).reducedSection z).prod
        (sectionDifferential (D.component k).reducedSection z)) := by
  classical
  obtain ⟨x,hx,_,htx⟩ := D.component_intersection_one d i j hij ha
  obtain ⟨y,hy,_,hty⟩ := D.component_intersection_one d i k hik hb
  obtain ⟨z,hz,_,htz⟩ := D.component_intersection_one d j k hjk hc
  have hxm : x ∈ i.val ∩ j.val := by rw [hx]; simp
  have hym : y ∈ i.val ∩ k.val := by rw [hy]; simp
  have hzm : z ∈ j.val ∩ k.val := by rw [hz]; simp
  have hxy (h : x = y) : x = z := by
    have hm : x ∈ j.val ∩ k.val := ⟨hxm.2,h ▸ hym.2⟩
    rw [hz] at hm
    simpa using hm
  have hxz (h : x = z) : x = y := by
    have hm : x ∈ i.val ∩ k.val := ⟨hxm.1,h ▸ hzm.2⟩
    rw [hy] at hm
    simpa using hm
  have hyz (h : y = z) : x = y := by
    have hm : y ∈ i.val ∩ j.val := ⟨hym.1,h ▸ hzm.1⟩
    rw [hx] at hm
    simpa using hm.symm
  refine ⟨x,y,z,hx,hy,hz,?_,htx,hty,htz⟩
  by_cases h : x = y
  · exact .inl ⟨h,h.symm.trans (hxy h)⟩
  · exact .inr ⟨h,fun hz ↦ h (hxz hz),fun hz ↦ h (hyz hz)⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
