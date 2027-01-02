module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# The total canonical degree from a single nonvanishing evaluation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))

omit [CompactSpace X] [CompactSpace B] [ConnectedSpace B] in
omit [T2Space B] in
theorem degree_eq_zero_of_nonzero_on_fiber
    (h : ∀ x, p x = b → s.val x ≠ 0) : D.degree d L = 0 := by
  have he : commonZeros (fiberDivisorSection hp b) s = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ h x ((fiberDivisorSection_zero_iff hp b x).mp hx.1) hx.2
  exact (D.degree_eq_zero_iff d (he ▸ finite_empty)).mpr he

omit [CompactSpace X] [CompactSpace B] [ConnectedSpace B] in
omit [T2Space B] in
theorem degree_eq_zero_of_evaluation {u : (A.pullback hp).Hom L}
    (h : ∀ x, p x = b → u.val x ≠ 0) : D.degree d L = 0 := by
  have hz := D.degree_eq_zero_of_nonzero_on_fiber hp b d (s := u) h
  rwa [D.degree_homLine,D.degree_fiber_zero hp b d A,sub_zero] at hz

theorem degree_eq_zero_of_evaluation_at
    (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
    {u : (A.pullback hp).Hom L} (h : ∀ x, p x = c → u.val x ≠ 0) : D.degree d L = 0 := by
  rw [D.degree_fiber_eq hp b d c H]
  exact H.degree_eq_zero_of_evaluation hp c A d h

include D d in
theorem arithmeticGenus_eq_one_of_evaluation_at
    (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
    {u : (A.pullback hp).Hom (canonicalLine E X)} (h : ∀ x, p x = c → u.val x ≠ 0) :
    arithmeticGenus (fiberDivisorSection hp b) = 1 := by
  have he := D.fiber_arithmeticGenus hp b d
  rw [D.degree_eq_zero_of_evaluation_at hp b A d c H h] at he
  omega

variable [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (hc : IsConnected (p ⁻¹' {b}))

include d hc in
theorem primitive_genus_one_of_evaluation_at
    (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
    {u : (A.pullback hp).Hom (canonicalLine E X)} (h : ∀ x, p x = c → u.val x ≠ 0) :
    arithmeticGenus D.primitiveSection = 1 :=
  D.primitive_arithmeticGenus_eq_one d (connected_fiber_support hp b hc).nonempty
    (D.fiber_self_intersection hp b d) (D.degree_eq_zero_of_evaluation_at hp b A d c H h)

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
include hc in
theorem evaluation_component_degree_zero (hm : IsRelativelyMinimal E p)
    (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
    {u : (A.pullback hp).Hom (canonicalLine E X)} (h : ∀ x, p x = c → u.val x ≠ 0)
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    (D.componentDivisor i).degree d ((A.pullback hp).homLine (canonicalLine E X)) = 0 := by
  rw [degree_homLine,D.component_degree_pullback hp b A d i,sub_zero]
  exact D.fiber_component_canonical_zero hp b d hc hm
    (D.degree_eq_zero_of_evaluation_at hp b A d c H h) i

end LineCocycle.IsCompactDivisor

end ComplexGeometry
