module

import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Component.WeightedDegree
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Arithmetic genus and normal degree after dividing the multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  [Fintype ↥(divisorComponents s)]

theorem degree_eq_multiplicity_mul (K : LineCocycle E X κ) :
    D.degree d K = D.multiplicity * D.primitiveDivisor.degree d K := by
  rw [D.degree_eq_sum_component,D.degree_weighted d D.primitiveWeight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc,← Nat.cast_mul,D.multiplicity_mul_primitiveWeight]

theorem primitive_degree_eq_zero_iff (hx : ∃ x, s.val x = 0) (K : LineCocycle E X κ) :
    D.primitiveDivisor.degree d K = 0 ↔ D.degree d K = 0 := by
  have hn : (D.multiplicity : ℤ) ≠ 0 := by exact_mod_cast (D.multiplicity_pos hx).ne'
  rw [D.degree_eq_multiplicity_mul,mul_eq_zero,or_iff_right hn]

theorem degree_primitiveLine (B : IsCompactDivisor a) :
    B.degree d L = D.multiplicity * B.degree d D.primitiveLine := by
  obtain ⟨e,_⟩ := D.exists_iso_primitive_pow
  rw [B.degree_eq_of_iso d e,B.degree_power]

theorem degree_primitiveLine_eq_zero_iff (hx : ∃ x, s.val x = 0) (B : IsCompactDivisor a) :
    B.degree d D.primitiveLine = 0 ↔ B.degree d L = 0 := by
  have hn : (D.multiplicity : ℤ) ≠ 0 := by exact_mod_cast (D.multiplicity_pos hx).ne'
  rw [D.degree_primitiveLine d B,mul_eq_zero,or_iff_right hn]

theorem primitive_self_eq_zero (hx : ∃ x, s.val x = 0) (hz : D.degree d L = 0) :
    D.primitiveDivisor.degree d D.primitiveLine = 0 :=
  (D.degree_primitiveLine_eq_zero_iff d hx _).mpr
    ((D.primitive_degree_eq_zero_iff d hx _).mpr hz)

theorem primitive_arithmeticGenus [CompactSpace X]
    (hx : ∃ x, s.val x = 0) (hz : D.degree d L = 0) :
    arithmeticGenus s - 1 =
      D.multiplicity * (arithmeticGenus D.primitiveSection - 1) := by
  have he := D.arithmeticGenus_eq_degree d
  have hf := D.primitiveDivisor.arithmeticGenus_eq_degree d
  rw [D.primitive_self_eq_zero d hx hz,add_zero] at hf
  rw [hz,add_zero,D.degree_eq_multiplicity_mul,← hf] at he
  linarith

include d in
theorem primitive_arithmeticGenus_eq_one [CompactSpace X]
    (hx : ∃ x, s.val x = 0) (hz : D.degree d L = 0)
    (hk : D.degree d (canonicalLine E X) = 0) :
    arithmeticGenus D.primitiveSection = 1 := by
  have he := D.primitiveDivisor.arithmeticGenus_eq_degree d
  rw [D.primitive_self_eq_zero d hx hz,(D.primitive_degree_eq_zero_iff d hx _).mpr hk] at he
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
