module

import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Normalization.IrreducibleGenus

/-!
# Components of a relatively minimal fiber of arithmetic genus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix RiemannSphere
open scoped RiemannSphere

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

include hc hm

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
omit [T1Space B] in
theorem fiber_component_adjunction (hk : D.degree d (canonicalLine E X) = 0)
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    2 * (D.component i).arithmeticGenus - 2 = D.componentMatrix d i i := by
  have hz := D.fiber_component_canonical_zero hp b d hc hm hk i
  rw [D.componentMatrix_apply,IsAnalyticHypersurface.arithmeticGenus,
    (D.componentDivisor i).arithmeticGenus_eq_degree d,hz,zero_add]

omit [T1Space B] in
theorem fiber_component_of_reducible [Nontrivial ↥(divisorComponents (fiberDivisorSection hp b))]
    (hk : D.degree d (canonicalLine E X) = 0)
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    D.componentMatrix d i i = -2 ∧ (D.component i).arithmeticGenus = 0 ∧
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val := by
  have he := D.fiber_component_adjunction hp b d hc hm hk i
  have hn := D.fiber_diagonal_neg hp b d hc i
  have hr := (D.component i).isReduced_reducedSection
  have hg : 0 ≤ (D.component i).arithmeticGenus :=
    hr.arithmeticGenus_nonneg_of_irreducible d i.property.1.1
  have hz : (D.component i).arithmeticGenus = 0 := by omega
  exact ⟨by omega,hz,(hr.arithmeticGenus_eq_zero_iff_rational d i.property.1.1).mp hz⟩

omit hc hm [CompactSpace X] in
omit [T1Space B] in
theorem fiber_diagonal_eq_zero [Subsingleton ↥(divisorComponents (fiberDivisorSection hp b))]
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    D.componentMatrix d i i = 0 := by
  have hz := D.componentMatrix_mul_weight d (D.component_degree_fiber hp b d)
  have he : ∑ j, D.componentMatrix d i j * (D.weight j : ℤ) = 0 := congrFun hz i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ (hj (Subsingleton.elim j i)).elim)] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast (D.weight_pos i).ne')

omit hc hm in
omit [T1Space B] in
theorem fiber_component_of_irreducible [Subsingleton ↥(divisorComponents (fiberDivisorSection hp b))]
    (hk : D.degree d (canonicalLine E X) = 0)
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    D.componentMatrix d i i = 0 ∧ (D.component i).arithmeticGenus = 1 := by
  have he := D.fiber_diagonal_eq_zero hp b d i
  rw [D.degree_eq_sum_component,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ (hj (Subsingleton.elim j i)).elim)] at hk
  have hz := (mul_eq_zero.mp hk).resolve_left (by exact_mod_cast (D.weight_pos i).ne')
  have ha := (D.componentDivisor i).arithmeticGenus_eq_degree d
  rw [D.componentMatrix_apply] at he
  rw [IsAnalyticHypersurface.arithmeticGenus]
  exact ⟨he,by omega⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
