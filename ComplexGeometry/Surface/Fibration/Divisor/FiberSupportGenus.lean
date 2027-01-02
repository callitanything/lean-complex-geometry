module

import ComplexGeometry.Surface.Divisor.Connected.NontrivialDivisorLine
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Connected.ConnectedReducedDivisor
import ComplexGeometry.Surface.Fibration.Divisor.FiberNormalOrder
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus

/-!
# Positive arithmetic genus on the reduced support of a multiple fiber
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
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

include hc in
omit [T2Space B] in
theorem degree_primitive_of_vertical (H : IsCompactDivisor s)
    (hs : ∀ x, s.val x = 0 → p x = b) : H.degree d D.primitiveLine = 0 := by
  apply (D.degree_primitiveLine_eq_zero_iff d (connected_fiber_support hp b (hc b)).nonempty H).mpr
  exact H.degree_pullback_of_constant hp b (line (point b)) d hs

include hpr hc D in
theorem arithmeticGenus_pos_of_multiple (H : IsCompactDivisor s)
    (hz : ∀ x, s.val x = 0 ↔ p x = b) (hn : H.IsNumericallyConnected d)
    (hm : 1 < D.multiplicity) : 1 ≤ arithmeticGenus s := by
  refine H.arithmeticGenus_pos_of_nontrivial d D.primitiveLine hn ?_ ?_
  · intro j
    apply D.degree_primitive_of_vertical hp b hc d
    intro x hx
    exact (hz x).mp (component_zero j (((H.component j).isReduced_reducedSection.eq_zero_iff x).mp hx))
  · have ht := D.trivial_primitivePower_iff hp b hpr hc hz (↑(1 : ℕ))
    rw [Int.natCast_dvd_natCast,Nat.dvd_one,Nat.cast_one,power_one] at ht
    exact mt ht.mp hm.ne'

include hpr hc D d in
theorem arithmeticGenus_pos_of_reduced_fiber (hr : L.IsReducedSection s (p ⁻¹' {b}))
    (hm : 1 < D.multiplicity) : 1 ≤ arithmeticGenus s := by
  have hs : {x | s.val x = 0} ⊆ {x | (fiberDivisorSection hp b).val x = 0} :=
    fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).mpr ((hr.eq_zero_iff x).mp hx)
  have H := D.of_subset hs
  exact D.arithmeticGenus_pos_of_multiple hp b hpr hc d H hr.eq_zero_iff
    (H.isNumericallyConnected_of_reduced d hr (hc b)) hm

end LineCocycle.IsCompactDivisor

end ComplexGeometry
