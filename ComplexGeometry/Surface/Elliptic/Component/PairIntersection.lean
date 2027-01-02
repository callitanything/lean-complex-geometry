module

import ComplexGeometry.Surface.Elliptic.Component.GenusOneComponents
import ComplexGeometry.Surface.Elliptic.Component.GenusOneMultiplicity
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Pairwise intersections of components of an elliptic fiber

The two-component test vector gives the intersection bound and its equality
case for a relatively minimal elliptic fibration. No section is required.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Matrix
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

private theorem pair_quadratic_form {I : Type*} [Fintype I] [DecidableEq I] (Q : Matrix I I ℤ)
    (i j : I) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ Q *ᵥ
        (Pi.single i 1 + Pi.single j 1) =
      Q i i + Q i j + Q j i + Q j j := by
  classical
  simp [mulVec_add, add_dotProduct, Matrix.col_apply]; ring

private theorem triple_quadratic_form {I : Type*} [Fintype I] [DecidableEq I] (Q : Matrix I I ℤ)
    (i j k : I) :
    (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) ⬝ᵥ Q *ᵥ
        (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) =
      Q i i + Q i j + Q i k + Q j i + Q j j + Q j k + Q k i + Q k j + Q k k := by
  classical
  simp [mulVec_add, add_dotProduct, Matrix.col_apply]; ring

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

namespace IsEllipticFibration

omit [FiniteDimensional ℂ E] [T2Space B] [T2Space X] in
include f in
private theorem compact_connected_base : CompactSpace B ∧ ConnectedSpace B := by
  have hc : IsPreconnected (univ : Set B) :=
    f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
  let : PreconnectedSpace B := ⟨hc⟩
  exact ⟨f.surjective.compactSpace f.holomorphic.continuous,⟨f.nonempty⟩⟩

/-- Every component of a reducible relatively minimal elliptic fiber has
self-intersection minus two and is an embedded rational curve. -/
theorem component_of_reducible (hm : IsRelativelyMinimal E p)
    [Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    D.componentMatrix f.dimension i i = -2 ∧ (D.component i).arithmeticGenus = 0 ∧
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  obtain ⟨_,_⟩ := f.compact_connected_base
  obtain ⟨e,c,hd,_,hg⟩ := f.exists_regularFiber
  have hcan := D.canonical_degree_of_genus_one f.holomorphic b f.connected f.dimension e c hd hg
  exact D.fiber_component_of_reducible f.holomorphic b f.dimension (f.connected b) hm hcan i

/-- Two distinct reduced components of a relatively minimal elliptic fiber
have intersection number at most two. -/
theorem component_intersection_le_two (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    D.componentMatrix f.dimension i j ≤ 2 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hi := (f.component_of_reducible b hm i).1
  have hj := (f.component_of_reducible b hm j).1
  have hq := D.fiber_nonpos f.holomorphic b f.dimension (Pi.single i 1 + Pi.single j 1)
  rw [pair_quadratic_form, hi, hj, (D.componentMatrix_isSymm f.dimension).apply i j] at hq
  omega

/-- Equality in the pairwise bound determines the support and gives the
same multiplicity on both components. -/
theorem component_intersection_eq_two (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    D.componentMatrix f.dimension i j = 2 →
      (∀ k, k = i ∨ k = j) ∧ D.weight i = D.multiplicity ∧ D.weight j = D.multiplicity := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  intro htwo
  have hi := (f.component_of_reducible b hm i).1
  have hj := (f.component_of_reducible b hm j).1
  let v := (Pi.single i 1 + Pi.single j 1 : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) → ℤ)
  have hq : v ⬝ᵥ D.componentMatrix f.dimension *ᵥ v = 0 := by
    rw [show v = Pi.single i 1 + Pi.single j 1 from rfl, pair_quadratic_form,
      hi, hj, (D.componentMatrix_isSymm f.dimension).apply i j, htwo]
    norm_num
  obtain ⟨k,hk⟩ := (D.fiber_eq_zero_iff f.holomorphic b f.dimension (f.connected b) v).mp hq
  have hpos : (0 : ℤ) < D.primitiveWeight i := by exact_mod_cast D.primitiveWeight_pos i
  have hi1 : k * (D.primitiveWeight i : ℤ) = 1 := by
    simpa [v,hij] using (hk i).symm
  have hki : k = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi1 with h | h
    · exact h.1
    · omega
  have hpi : D.primitiveWeight i = 1 := by
    have h : (D.primitiveWeight i : ℤ) = 1 := by simpa [hki] using hi1
    exact_mod_cast h
  have hpj : D.primitiveWeight j = 1 := by
    have h : (D.primitiveWeight j : ℤ) = 1 := by
      simpa [v,hij,hij.symm,hki] using (hk j).symm
    exact_mod_cast h
  refine ⟨?_,?_,?_⟩
  · intro t
    by_contra hn
    have hti : t ≠ i := fun h ↦ hn (Or.inl h)
    have htj : t ≠ j := fun h ↦ hn (Or.inr h)
    have ht : (0 : ℤ) < D.primitiveWeight t := by exact_mod_cast D.primitiveWeight_pos t
    have hz : (D.primitiveWeight t : ℤ) = 0 := by
      simpa [v,hti,htj,hki] using (hk t).symm
    omega
  · simpa [hpi] using (D.multiplicity_mul_primitiveWeight i).symm
  · simpa [hpj] using (D.multiplicity_mul_primitiveWeight j).symm

/-- If the fiber has exactly two components, their intersection number is two. -/
theorem two_components_intersection_eq_two (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ t, t = i ∨ t = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    D.componentMatrix f.dimension i j = 2 := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hi := (f.component_of_reducible b hm i).1
  have hj := (f.component_of_reducible b hm j).1
  have hnonneg := D.componentMatrix_nonneg f.dimension i j hij
  have hbound := f.component_intersection_le_two b hm i j hij
  have hcases : D.componentMatrix f.dimension i j = 0 ∨
      D.componentMatrix f.dimension i j = 1 ∨ D.componentMatrix f.dimension i j = 2 := by omega
  have hu : (Finset.univ : Finset ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) = {i,j} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover t
  have hw := D.componentMatrix_mul_weight f.dimension (D.component_degree_fiber f.holomorphic b f.dimension)
  have hwi := congrFun hw i
  have hwj := congrFun hw j
  have hsym := (D.componentMatrix_isSymm f.dimension).apply i j
  simp [Matrix.mulVec, dotProduct, hu, hi, hj, hij, hsym] at hwi hwj
  have wi : (0 : ℤ) < D.weight i := by exact_mod_cast D.weight_pos i
  have wj : (0 : ℤ) < D.weight j := by exact_mod_cast D.weight_pos j
  rcases hcases with h | h | h <;> simp [h] at hwi hwj <;> omega

/-- Three pairwise intersecting components exhaust the fiber; their
pairwise intersections are one and their multiplicities agree. -/
theorem three_component_triangle (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    0 < D.componentMatrix f.dimension i j →
    0 < D.componentMatrix f.dimension i k →
    0 < D.componentMatrix f.dimension j k →
      (∀ t, t = i ∨ t = j ∨ t = k) ∧
      (∀ t, D.weight t = D.multiplicity) ∧
      D.componentMatrix f.dimension i j = 1 ∧
      D.componentMatrix f.dimension i k = 1 ∧
      D.componentMatrix f.dimension j k = 1 := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  intro ha hb hc
  have hi := (f.component_of_reducible b hm i).1
  have hj := (f.component_of_reducible b hm j).1
  have hk := (f.component_of_reducible b hm k).1
  let v := (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 :
    ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) → ℤ)
  have hq := D.fiber_nonpos f.holomorphic b f.dimension v
  rw [show v = Pi.single i 1 + Pi.single j 1 + Pi.single k 1 from rfl,
    triple_quadratic_form, hi, hj, hk, (D.componentMatrix_isSymm f.dimension).apply i j,
    (D.componentMatrix_isSymm f.dimension).apply i k,
    (D.componentMatrix_isSymm f.dimension).apply j k] at hq
  have ha1 : D.componentMatrix f.dimension i j = 1 := by omega
  have hb1 : D.componentMatrix f.dimension i k = 1 := by omega
  have hc1 : D.componentMatrix f.dimension j k = 1 := by omega
  have hq0 : v ⬝ᵥ D.componentMatrix f.dimension *ᵥ v = 0 := by
    rw [show v = Pi.single i 1 + Pi.single j 1 + Pi.single k 1 from rfl,
      triple_quadratic_form, hi, hj, hk, (D.componentMatrix_isSymm f.dimension).apply i j,
      (D.componentMatrix_isSymm f.dimension).apply i k,
      (D.componentMatrix_isSymm f.dimension).apply j k, ha1, hb1, hc1]
    norm_num
  obtain ⟨z,hz⟩ := (D.fiber_eq_zero_iff f.holomorphic b f.dimension (f.connected b) v).mp hq0
  have hpos : (0 : ℤ) < D.primitiveWeight i := by exact_mod_cast D.primitiveWeight_pos i
  have hi1 : z * (D.primitiveWeight i : ℤ) = 1 := by
    simpa [v,hij,hik] using (hz i).symm
  have hz1 : z = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi1 with h | h
    · exact h.1
    · omega
  have hsupport : ∀ t, t = i ∨ t = j ∨ t = k := by
    intro t
    by_contra hn
    have hti : t ≠ i := fun h ↦ hn (Or.inl h)
    have htj : t ≠ j := fun h ↦ hn (Or.inr (Or.inl h))
    have htk : t ≠ k := fun h ↦ hn (Or.inr (Or.inr h))
    have ht : (0 : ℤ) < D.primitiveWeight t := by exact_mod_cast D.primitiveWeight_pos t
    have hzero : (D.primitiveWeight t : ℤ) = 0 := by
      simpa [v,hti,htj,htk,hz1] using (hz t).symm
    omega
  refine ⟨hsupport,?_,ha1,hb1,hc1⟩
  intro t
  have hv : v t = 1 := by
    rcases hsupport t with rfl | rfl | rfl <;> simp [v,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  have hprim : D.primitiveWeight t = 1 := by
    have h : (D.primitiveWeight t : ℤ) = 1 := by simpa [hz1,hv] using (hz t).symm
    exact_mod_cast h
  simpa [hprim] using (D.multiplicity_mul_primitiveWeight t).symm

/-- If a relatively minimal elliptic fiber has exactly three components,
they form a triangle with equal multiplicities. -/
theorem three_components_form_triangle (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ t, t = i ∨ t = j ∨ t = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (∀ t, D.weight t = D.multiplicity) ∧
      D.componentMatrix f.dimension i j = 1 ∧
      D.componentMatrix f.dimension i k = 1 ∧
      D.componentMatrix f.dimension j k = 1 := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hi := (f.component_of_reducible b hm i).1
  have hj := (f.component_of_reducible b hm j).1
  have hk := (f.component_of_reducible b hm k).1
  have ha0 := D.componentMatrix_nonneg f.dimension i j hij
  have hb0 := D.componentMatrix_nonneg f.dimension i k hik
  have hc0 := D.componentMatrix_nonneg f.dimension j k hjk
  have ha2 := f.component_intersection_le_two b hm i j hij
  have hb2 := f.component_intersection_le_two b hm i k hik
  have hc2 := f.component_intersection_le_two b hm j k hjk
  have ha_ne : D.componentMatrix f.dimension i j ≠ 2 := by
    intro h
    have htwo := (f.component_intersection_eq_two b hm i j hij h).1 k
    rcases htwo with h | h <;> subst k <;> contradiction
  have hb_ne : D.componentMatrix f.dimension i k ≠ 2 := by
    intro h
    have htwo := (f.component_intersection_eq_two b hm i k hik h).1 j
    rcases htwo with h | h <;> subst j <;> contradiction
  have hc_ne : D.componentMatrix f.dimension j k ≠ 2 := by
    intro h
    have htwo := (f.component_intersection_eq_two b hm j k hjk h).1 i
    rcases htwo with h | h <;> subst i <;> contradiction
  have ha : D.componentMatrix f.dimension i j = 0 ∨ D.componentMatrix f.dimension i j = 1 := by omega
  have hb : D.componentMatrix f.dimension i k = 0 ∨ D.componentMatrix f.dimension i k = 1 := by omega
  have hc : D.componentMatrix f.dimension j k = 0 ∨ D.componentMatrix f.dimension j k = 1 := by omega
  have hu : (Finset.univ : Finset ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) = {i,j,k} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover t
  have hw := D.componentMatrix_mul_weight f.dimension (D.component_degree_fiber f.holomorphic b f.dimension)
  have hwi := congrFun hw i
  have hwj := congrFun hw j
  have hwk := congrFun hw k
  have hsymij := (D.componentMatrix_isSymm f.dimension).apply i j
  have hsymik := (D.componentMatrix_isSymm f.dimension).apply i k
  have hsymjk := (D.componentMatrix_isSymm f.dimension).apply j k
  simp [Matrix.mulVec, dotProduct, hu, hi, hj, hk, hij, hik, hjk,
    hsymij, hsymik, hsymjk] at hwi hwj hwk
  have wi : (0 : ℤ) < D.weight i := by exact_mod_cast D.weight_pos i
  have wj : (0 : ℤ) < D.weight j := by exact_mod_cast D.weight_pos j
  have wk : (0 : ℤ) < D.weight k := by exact_mod_cast D.weight_pos k
  have hpos : 0 < D.componentMatrix f.dimension i j ∧
      0 < D.componentMatrix f.dimension i k ∧ 0 < D.componentMatrix f.dimension j k := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp [ha,hb,hc] at hwi hwj hwk <;> omega
  exact (f.three_component_triangle b hm i j k hij hik hjk hpos.1 hpos.2.1 hpos.2.2).2

end IsEllipticFibration

end ComplexGeometry
