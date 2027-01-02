module

import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrameIso
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrame

/-!
# Principal divisors and degree

On a smooth curve the kernel of the map from divisors to the Picard
group consists precisely of divisors of meromorphic functions. On a
compact connected curve a meromorphic frame exists for every line and
its divisor computes the degree.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CurveDivisor LineCocycle

namespace CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B]

theorem isTrivial_iff_principal (D : Function.locallyFinsupp B ℤ) :
    (line D).IsTrivial ↔
      ∃ f : B → ℂ, ∀ b, CurveMeromorphicAt f b ∧ curveMeromorphicOrderAt f b = (D b : WithTop ℤ) := by
  rw [← picardClass_eq_one_iff, ← picardClass_trivial,
    ← hasMeromorphicDivisor_iff_picardClass]
  have hh (f : B → ℂ) : (LineCocycle.trivial ℂ B).coeff f () = f := by
    funext x
    exact (LineCocycle.trivial ℂ B).coeff_indexAt f x
  simp only [HasMeromorphicDivisor, hh]

theorem picardClass_eq_iff_principal_sub (D D' : Function.locallyFinsupp B ℤ) :
    (line D).picardClass = (line D').picardClass ↔ ∃ f : B → ℂ, ∀ b,
      CurveMeromorphicAt f b ∧ curveMeromorphicOrderAt f b = ((D b - D' b : ℤ) : WithTop ℤ) := by
  have hmul : (line (D - D')).picardClass * (line D').picardClass = (line D).picardClass := by
    rw [← picardClass_add, sub_add_cancel]
  have ht : (line D).picardClass = (line D').picardClass ↔ (line (D - D')).IsTrivial := by
    rw [← picardClass_eq_one_iff]
    constructor
    · intro h
      apply mul_right_cancel (b := (line D').picardClass)
      simpa only [one_mul] using hmul.trans h
    · intro h
      rw [h, one_mul] at hmul
      exact hmul.symm
  rw [ht, isTrivial_iff_principal]
  rfl

end CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {ι : Type*}
  {D : Function.locallyFinsupp B ℤ} {L : LineCocycle ℂ B ι} {s : B → ℂ}

theorem LineCocycle.exists_meromorphic_divisor (L : LineCocycle ℂ B ι) :
    ∃ (D : Function.locallyFinsupp B ℤ) (s : B → ℂ), L.HasMeromorphicDivisor s D := by
  obtain ⟨D, hD⟩ := L.exists_divisor
  obtain ⟨s, hs⟩ := (hasMeromorphicDivisor_iff_picardClass (D := D) (L := L)).mpr hD
  exact ⟨D, s, hs⟩

theorem LineCocycle.HasMeromorphicDivisor.degree_eq (h : L.HasMeromorphicDivisor s D) :
    L.degree = CurveDivisor.degree D := by
  have hp := (hasMeromorphicDivisor_iff_picardClass (D := D) (L := L)).mp ⟨s, h⟩
  exact (degree_eq_of_picardClass hp).symm.trans (degree_divisor D)

theorem CurveDivisor.degree_of_principal {f : B → ℂ}
    (h : ∀ b, CurveMeromorphicAt f b ∧ curveMeromorphicOrderAt f b = (D b : WithTop ℤ)) :
    CurveDivisor.degree D = 0 := by
  have ht : (line D).IsTrivial := (isTrivial_iff_principal D).mpr ⟨f, h⟩
  exact (degree_divisor D).symm.trans ht.degree_eq_zero

end ComplexGeometry
