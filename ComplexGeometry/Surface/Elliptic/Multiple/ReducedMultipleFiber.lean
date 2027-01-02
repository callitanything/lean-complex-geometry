module

import ComplexGeometry.Surface.Fibration.Divisor.FiberSupportGenus
import ComplexGeometry.Surface.Divisor.Component.ReducedCriterion
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# The primitive divisor of a multiple elliptic fiber is reduced
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

include hc hmin hk hm

theorem primitive_isReduced_of_multiple :
    D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) := by
  have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    rw [← fiberDivisor_support hp b]
    exact D.hypersurface
  obtain ⟨L,s,hr⟩ := ha.exists_reduced_section
  have hs : {x | s.val x = 0} ⊆ {x | (fiberDivisorSection hp b).val x = 0} :=
    fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).mpr ((hr.eq_zero_iff x).mp hx)
  have H := D.of_subset hs
  have hd := D.degree_zero_of_components d (canonicalLine E X) H hs
    (D.fiber_component_canonical_zero hp b d (hc b) hmin hk)
  have he := H.arithmeticGenus_eq_degree d
  have hg := D.arithmeticGenus_pos_of_reduced_fiber hp b hp.continuous.isProperMap hc d hr hm
  apply D.primitiveDivisor.isReduced_of_degree_self_ge d
    (D.fiber_primitive_numericallyConnected hp b d (hc b)) hr
    (fun x ↦ (D.primitive_zero_iff x).trans (fiberDivisorSection_zero_iff hp b x)) H
  rw [D.degree_primitive_of_vertical hp b hc d H (fun x ↦ (hr.eq_zero_iff x).mp)]
  omega

theorem primitiveWeight_eq_one_of_multiple
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) : D.primitiveWeight i = 1 := by
  have hr := D.primitive_isReduced_of_multiple hp b hc d hmin hk hm
  have h := D.transverse i
  rw [fiberDivisor_support] at h
  have he := (hr.orderAlong_eq_one_iff h.1).mpr h
  rw [← D.weightOn_weighted i D.primitiveWeight]
  change (D.primitiveLine.orderAlong D.primitiveSection (D.arc i)).toNat = 1
  rw [he]
  rfl

theorem weight_eq_multiplicity_of_multiple
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) : D.weight i = D.multiplicity := by
  rw [← D.multiplicity_mul_primitiveWeight,D.primitiveWeight_eq_one_of_multiple hp b hc d hmin hk hm,
    mul_one]

end LineCocycle.IsCompactDivisor

end ComplexGeometry
