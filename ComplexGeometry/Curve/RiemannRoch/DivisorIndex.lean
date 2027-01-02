module

import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Point.Index
public import ComplexGeometry.Curve.Divisor.DivisorDegree
import ComplexGeometry.Curve.Divisor.DivisorClass

/-!
# The change of index under an arbitrary signed divisor twist

Invariance under isomorphism and the point sequence suffice to handle
both signs. In particular, isomorphic divisor lines have the same degree.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]

open CurveDivisor

theorem index01_tensor_divisor (L : LineCocycle ℂ B ι)
    (D : Function.locallyFinsupp B ℤ) :
    (L.tensor (line D)).index01 = L.index01 + CurveDivisor.degree D := by
  have hstep (A : Function.locallyFinsupp B ℤ) (b : B) :
      (L.tensor (line (A + point b))).index01 = (L.tensor (line A)).index01 + 1 := by
    have hpic : (L.tensor (line (A + point b))).picardClass =
        ((L.tensor (line A)).tensor (line (point b))).picardClass := by
      rw [picardClass_tensor, picardClass_add, picardClass_tensor, picardClass_tensor, mul_assoc]
    exact (index01_eq_of_picardClass hpic).trans
      ((isPointSection b).index01_tensor (L.tensor (line A)))
  induction D using CurveDivisor.induction_on with
  | zero =>
    have hz : (line (0 : Function.locallyFinsupp B ℤ)).picardClass = 1 := by
      exact (toPicard B).map_one
    have hp : (L.tensor (line (0 : Function.locallyFinsupp B ℤ))).picardClass = L.picardClass := by
      rw [picardClass_tensor, hz, mul_one]
    simpa using index01_eq_of_picardClass hp
  | add A b ih =>
    rw [hstep, ih, map_add, degree_point]
    omega
  | sub A b ih =>
    have hh := hstep (A - point b) b
    rw [sub_add_cancel, ih] at hh
    rw [map_sub, degree_point]
    omega

theorem index01_divisor (D : Function.locallyFinsupp B ℤ) :
    (line D).index01 = (trivial ℂ B).index01 + CurveDivisor.degree D := by
  have h := index01_tensor_divisor (trivial ℂ B) D
  rw [(trivialTensor (line D)).index01_eq] at h
  exact h

theorem degree_eq_of_divisor_picardClass_eq {D D' : Function.locallyFinsupp B ℤ}
    (h : (line D).picardClass = (line D').picardClass) :
    CurveDivisor.degree D = CurveDivisor.degree D' := by
  have he := index01_eq_of_picardClass h
  rw [index01_divisor, index01_divisor] at he
  omega

end ComplexGeometry.LineCocycle
