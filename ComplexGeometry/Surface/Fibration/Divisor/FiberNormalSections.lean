module

import ComplexGeometry.Surface.Fibration.Divisor.FiberNormalOrder
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Connected.ConnectedDivisorSections
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Sections of powers of the normal bundle of the primitive divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

open Module

variable (d : finrank ℂ E = 2)

omit [T2Space B] in
theorem normalPower_multidegree_eq_zero (hn : (p ⁻¹' {b}).Nonempty) (k : ℤ)
    (j : ↥(divisorComponents D.primitiveSection)) :
    D.primitiveDivisor.multidegree d
      (isDivisorLine_divisorModule (D.primitiveLine.power k) D.primitiveSection) j = 0 := by
  rw [D.primitiveDivisor.multidegree_divisorModule j d,← D.primitiveDivisor.degree_component j d,
    degree_power]
  apply mul_eq_zero_of_right
  have hx : ∃ x, (fiberDivisorSection hp b).val x = 0 := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,(fiberDivisorSection_zero_iff hp b x).mpr hx⟩
  apply (D.degree_primitiveLine_eq_zero_iff d hx _).mpr
  apply degree_pullback_of_constant hp b
  intro x hx'
  exact (fiberDivisorSection_zero_iff hp b x).mp ((D.primitive_zero_iff x).mp
    (component_zero j (((D.primitiveDivisor.component j).isReduced_reducedSection.eq_zero_iff x).mp hx')))

include hpr hc d in
theorem finrank_normalPower (k : ℤ) :
    finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection (D.primitiveLine.power k)) 0) =
      if (D.multiplicity : ℤ) ∣ k then 1 else 0 := by
  have hn := D.fiber_primitive_numericallyConnected hp b d (hc b)
  have H := isDivisorLine_divisorModule (D.primitiveLine.power k) D.primitiveSection
  have hd : ∀ j, D.primitiveDivisor.multidegree d H j ≤ 0 :=
    fun j ↦ (D.normalPower_multidegree_eq_zero hp b d (hc b).nonempty k j).le
  have he := (hn.finrank_eq_one_iff D.primitiveDivisor d H hd).trans
    (D.trivial_normalPower_iff hp b hpr hc k)
  split
  · exact he.mpr ‹_›
  · have hu := hn.finrank_le_one D.primitiveDivisor d H hd
    have hv := mt he.mp ‹_›
    omega

end LineCocycle.IsCompactDivisor

end ComplexGeometry
