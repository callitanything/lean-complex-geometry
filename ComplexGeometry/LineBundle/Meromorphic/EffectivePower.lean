module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Effectivity descends from a positive multiple of a difference of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : L.sections} {t : A.sections} {v : B.sections}
  (ha : algebraicDimension E X = 0)

include ha

/-- The comparison need not come with a chosen isomorphism. -/
theorem dividesSection_of_picardClass_eq (hs : s ≠ 0) (t : A.sections)
    (he : L.picardClass = A.picardClass) : DividesSection s t := by
  obtain ⟨e⟩ := (L.picardClass_eq_iff A).mp he
  obtain ⟨c,hc⟩ := exists_smul_of_algebraicDimension_zero ha
    ((map_ne_zero_iff e.sectionsEquiv e.sectionsEquiv.injective).mpr hs) t
  refine ⟨c • e.hom,?_⟩
  rw [← hc]
  apply Subtype.ext
  funext x
  change (c * e.hom.val x) * s.val x = c * (e.hom.val x * s.val x)
  exact mul_assoc _ _ _

/-- If the difference of two line systems has an effective positive
power, the first section divides every section of the second. -/
theorem dividesSection_of_effective_power (ht : t ≠ 0) (v : B.sections)
    (he : A.picardClass * L.picardClass = B.picardClass)
    {m : ℕ} (hm : 0 < m) {u : (L.power m).sections} (hu : u ≠ 0) :
    DividesSection t v := by
  apply (dividesSection_pow_iff_of_dense (dense_nonzero ht) hm).mp
  apply (dividesSection_tensorSections (A.powSection t m) u).trans
  apply dividesSection_of_picardClass_eq ha (tensorSections_ne_zero (powSection_ne_zero ht m) hu)
  rw [picardClass_tensor,picardClass_power,picardClass_power,picardClass_power,← he,mul_zpow]

/-- This cancellation works even if the power has torsion in its
kernel on the Picard group. Both effective presentations are used. -/
theorem exists_section_of_effective_power_difference (ht : t ≠ 0) (hv : v ≠ 0)
    (he : A.picardClass * L.picardClass = B.picardClass)
    {m : ℕ} (hm : 0 < m) {u : (L.power m).sections} (hu : u ≠ 0) :
    ∃ s : L.sections, s ≠ 0 := by
  obtain ⟨f,hf⟩ := dividesSection_of_effective_power ha ht v he hm hu
  obtain ⟨e⟩ := ((A.tensor L).picardClass_eq_iff B).mp
    ((A.picardClass_tensor L).trans he)
  refine ⟨e.toHomLine.sectionsEquiv.symm f,?_⟩
  intro h
  have h0 : f = 0 :=
    (map_eq_zero_iff e.toHomLine.sectionsEquiv.symm e.toHomLine.sectionsEquiv.symm.injective).mp h
  apply hv
  rw [← hf,h0]
  apply Subtype.ext
  funext x
  exact zero_mul _

end ComplexGeometry.LineCocycle
