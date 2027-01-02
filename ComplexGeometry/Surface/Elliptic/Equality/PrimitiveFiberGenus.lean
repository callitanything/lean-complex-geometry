module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactThickening
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Divisor.Structure.DivisorModuleIso
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Fibration.Divisor.FiberNormalSections
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# The genus formula for the primitive part of a compact fiber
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

include d in
omit [T2Space B] in
theorem fiber_primitive_square_zero (hn : (p ⁻¹' {b}).Nonempty) :
    D.primitiveDivisor.degree d D.primitiveLine = 0 :=
  D.primitive_self_eq_zero d
    (by obtain ⟨x,hx⟩ := hn; exact ⟨x,(fiberDivisorSection_zero_iff hp b x).mpr hx⟩)
    (D.fiber_self_intersection hp b d)

include d in
omit [T2Space B] in
theorem fiber_primitive_genus (hn : (p ⁻¹' {b}).Nonempty) :
    arithmeticGenus (fiberDivisorSection hp b) - 1 =
      D.multiplicity * (arithmeticGenus D.primitiveSection - 1) := by
  obtain ⟨e,he⟩ := D.exists_iso_primitive_pow
  rw [arithmeticGenus,arithmeticGenus,divisorStructureModule,divisorStructureModule,
    moduleEulerChar_eq_of_iso (divisorModuleIsoOfEquation e he _),
    D.primitiveDivisor.moduleEulerChar_multiple_of_square_zero d _
      (D.fiber_primitive_square_zero hp b d hn)]
  ring

include hpr hc d in
theorem finrank_normalPower_one (k : ℤ) :
    (finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection (D.primitiveLine.power k)) 1) : ℤ) =
    arithmeticGenus D.primitiveSection - 1 +
      (if (D.multiplicity : ℤ) ∣ k then 1 else 0) := by
  have he := D.primitiveDivisor.riemannRoch d (D.primitiveLine.power k)
  rw [degree_power,D.fiber_primitive_square_zero hp b d (hc b).nonempty,mul_zero,
    D.finrank_normalPower hp b hpr hc d k] at he
  split <;> split at he <;> first | contradiction | omega

include hpr hc d in
theorem multiplicity_dvd_finrank_sub_one [PreconnectedSpace X] :
    (D.multiplicity : ℤ) ∣
      (finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) : ℤ) - 1 :=
  ⟨_,(arithmeticGenus_eq_finrank_fiber hp b hpr hc d ▸
    D.fiber_primitive_genus hp b d (hc b).nonempty)⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
