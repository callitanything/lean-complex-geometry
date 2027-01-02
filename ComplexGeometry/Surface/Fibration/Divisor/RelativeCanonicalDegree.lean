module

public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# The canonical degree on every component of a relatively minimal fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

section General

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

theorem degree_eq_sum_component [Fintype ↥(divisorComponents s)] (K : LineCocycle E X κ) :
    D.degree d K = ∑ j : ↥(divisorComponents s), (D.weight j : ℤ) *
      (D.componentDivisor j).degree d K := by
  simp only [D.degree_component,D.degree_eq_sum]

theorem degree_eq_zero_iff_components (h : ∀ i, 0 ≤ (D.componentDivisor i).degree d K) :
    D.degree d K = 0 ↔ ∀ i, (D.componentDivisor i).degree d K = 0 := by
  let := D.finite.fintype
  rw [D.degree_eq_sum_component,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (h i))]
  exact ⟨fun he i ↦ (mul_eq_zero.mp (he i (Finset.mem_univ _))).resolve_left
    (by exact_mod_cast (D.weight_pos i).ne'),fun he i _ ↦ mul_eq_zero_of_right _ (he i)⟩

theorem component_nonneg_of_subsingleton [Subsingleton ↥(divisorComponents s)]
    (h : 0 ≤ D.degree d K) : 0 ≤ (D.componentDivisor C).degree d K := by
  let := D.finite.fintype
  rw [D.degree_eq_sum_component,Finset.sum_eq_single_of_mem C (Finset.mem_univ _)
    (fun j _ hj ↦ (hj (Subsingleton.elim j C)).elim)] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast D.weight_pos C)

end IsCompactDivisor

end LineCocycle

end General

section Fiber

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

namespace LineCocycle.IsCompactDivisor

variable [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]
  (hc : IsConnected (p ⁻¹' {b}))
  (hm : IsRelativelyMinimal E p)

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
include hc hm in
omit [T1Space B] in
theorem fiber_component_canonical_nonneg (hk : 0 ≤ D.degree d (canonicalLine E X))
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    0 ≤ (D.componentDivisor i).degree d (canonicalLine E X) := by
  cases subsingleton_or_nontrivial ↥(divisorComponents (fiberDivisorSection hp b)) with
  | inl hs => exact D.component_nonneg_of_subsingleton i d hk
  | inr hs =>
    let := D.finite.fintype
    have hneg := D.fiber_diagonal_neg hp b d hc i
    rw [D.componentMatrix_apply,degree_eq_intersectionNumber] at hneg
    rw [degree_eq_intersectionNumber]
    exact (D.component i).isReduced_reducedSection.canonical_nonneg_of_vertical d
      i.property.1.1 hneg hm (b := b)
      (fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).mp (component_zero i hx))

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
include hc hm in
omit [T1Space B] in
theorem fiber_component_canonical_zero (hk : D.degree d (canonicalLine E X) = 0) :
    ∀ i, (D.componentDivisor i).degree d (canonicalLine E X) = 0 :=
  (D.degree_eq_zero_iff_components d
    (D.fiber_component_canonical_nonneg hp b d hc hm hk.ge)).mp hk

end LineCocycle.IsCompactDivisor

end Fiber

end ComplexGeometry
