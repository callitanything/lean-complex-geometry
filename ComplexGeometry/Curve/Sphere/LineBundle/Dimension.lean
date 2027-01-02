module

import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
import ComplexGeometry.Curve.Sphere.LineBundle.Point
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Dimension for twists by points and canonical powers on the projective line
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

variable {ν : Type*} {A : LineCocycle ℂ RiemannSphere ν} {d : ℤ}

theorem finrank_of_picardClass (hA : A.picardClass = hyperplane.picardClass ^ d) :
    Module.finrank ℂ A.sections = (d + 1).toNat := by
  obtain ⟨e⟩ := (picardClass_eq_iff A (hyperplane.power d)).mp (by
    rw [picardClass_power, hA])
  rw [e.finrank_eq, hyperplane_finrank_power]

theorem finrank_power_tensor_divisor (hA : A.picardClass = hyperplane.picardClass ^ d)
    (k : ℤ) (D : Function.locallyFinsupp RiemannSphere ℤ) :
    Module.finrank ℂ ((A.power k).tensor (line D)).sections =
      (k * d + degree D + 1).toNat := by
  apply finrank_of_picardClass
  rw [picardClass_tensor, picardClass_power, hA, divisor_picardClass, ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem finrank_canonical_tensor_divisor (D : Function.locallyFinsupp RiemannSphere ℤ) :
    Module.finrank ℂ ((canonicalLine ℂ RiemannSphere).tensor (line D)).sections =
      (degree D - 1).toNat := by
  have hh : ((canonicalLine ℂ RiemannSphere).tensor (line D)).picardClass =
      hyperplane.picardClass ^ (degree D - 2) := by
    rw [picardClass_tensor, canonical_picardClass, divisor_picardClass, ← zpow_add]
    congr 1
    ring
  have hf := finrank_of_picardClass hh
  convert hf using 1; congr 1; omega

theorem sphere_plurigenus (k : ℕ) :
    plurigenus ℂ RiemannSphere k = if k = 0 then 1 else 0 := by
  have hh : ((canonicalLine ℂ RiemannSphere).power (k : ℤ)).picardClass =
      hyperplane.picardClass ^ ((-2 : ℤ) * k) := by
    rw [picardClass_power, canonical_picardClass, ← zpow_mul]
  have hf := finrank_of_picardClass hh
  unfold plurigenus
  rw [← canonicalLine_sections (E := ℂ) (M := RiemannSphere) (m := (k : ℤ))]
  rw [hf]
  by_cases hk : k = 0
  · subst k; simp
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    simp [hk, hk']

theorem sphere_kodairaDimension : kodairaDimension ℂ RiemannSphere = ⊥ := by
  apply (kodairaDimension_eq_bot_iff ℂ RiemannSphere).mpr
  intro k hk
  simp [sphere_plurigenus, Nat.ne_of_gt hk]

end ComplexGeometry.RiemannSphere
