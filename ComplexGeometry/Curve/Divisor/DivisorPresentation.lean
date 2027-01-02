module

import ComplexGeometry.Curve.RiemannRoch.DivisorIndex
import ComplexGeometry.Curve.Divisor.Section.RootCriterion
public import ComplexGeometry.Curve.Divisor.DivisorClass
public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Point.Index

/-!
# Divisor presentations of all holomorphic lines on a compact connected curve

A twist by a sufficiently large multiple of a fixed point has positive
index, so it has a nonzero holomorphic section. Subtracting the twist
from its zero divisor gives the required presentation.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}

open CurveDivisor

namespace LineCocycle

theorem exists_section_of_index01_pos (h : 0 < L.index01) :
    ∃ s : L.sections, s ≠ 0 := by
  rw [index01_eq] at h
  have hp : 0 < Module.finrank ℂ L.sections := by
    have hn : (0 : ℤ) ≤ (Module.finrank ℂ (L.cohomology 1) : ℤ) := by positivity
    exact_mod_cast (show (0 : ℤ) < (Module.finrank ℂ L.sections : ℤ) by omega)
  let _ := Module.nontrivial_of_finrank_pos hp
  exact exists_ne 0

variable [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

theorem exists_effective_twist (L : LineCocycle ℂ B ι) (D : Function.locallyFinsupp B ℤ)
    (h : 0 < L.index01 + CurveDivisor.degree D) :
    ∃ Z : Function.locallyFinsupp B ℤ, 0 ≤ Z ∧ (line (Z - D)).picardClass = L.picardClass := by
  let T := L.tensor (line D)
  have ht : 0 < T.index01 := by
    simpa only [T, index01_tensor_divisor] using h
  obtain ⟨s, hs⟩ := exists_section_of_index01_pos ht
  let Z := T.zeroDivisor s hs
  obtain ⟨e, _⟩ := exists_iso_zeroDivisor hs
  refine ⟨Z, T.zeroDivisor_nonneg hs, ?_⟩
  have he : (line Z).picardClass = L.picardClass * (line D).picardClass := by
    exact e.picardClass_eq.trans (picardClass_tensor _ _)
  have hadd := picardClass_add (Z - D) D
  have heq : Z - D + D = Z := sub_add_cancel Z D
  rw [heq, he] at hadd
  exact mul_right_cancel hadd.symm

theorem exists_divisor (L : LineCocycle ℂ B ι) :
    ∃ D : Function.locallyFinsupp B ℤ, (line D).picardClass = L.picardClass := by
  classical
  let b : B := Classical.choice inferInstance
  let D : Function.locallyFinsupp B ℤ := Function.locallyFinsuppWithin.single b (1 - L.index01)
  have hd : CurveDivisor.degree D = 1 - L.index01 := degree_single b _
  have hp : 0 < L.index01 + CurveDivisor.degree D := by rw [hd]; omega
  obtain ⟨Z, _, hz⟩ := exists_effective_twist L D hp
  exact ⟨Z - D, hz⟩

end LineCocycle

theorem CurveDivisor.surjective_toPicard (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] :
    Surjective (toPicard B) := by
  intro a
  obtain ⟨L, hL⟩ := PicardGroup.exists_presentation a
  obtain ⟨D, hD⟩ := L.exists_divisor
  exact ⟨Multiplicative.ofAdd D, hD.trans hL⟩

end ComplexGeometry
