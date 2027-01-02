module

import ComplexGeometry.Curve.Degree.DegreeOneZero
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
import ComplexGeometry.Curve.Point.Powers

/-!
# Two independent sections in degree one force genus zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} {L : LineCocycle ℂ B ι} {s : L.sections} {b : B}

/-- Compare the exact dimensions of the powers of a point line with
Riemann–Roch beyond the canonical degree. -/
theorem genus_eq_zero_of_degree_one (hd : L.degree = 1)
    (h : 1 < finrank ℂ L.sections) : curveGenus B = 0 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨a,ha,hz⟩ := exists_nonzero_vanishing_of_one_lt_finrank h b
  have hp := isPointSection_of_degree_one hd ha hz
  obtain ⟨t,ht⟩ := exists_avoiding_of_one_lt_finrank h hp
  let n := 2 * curveGenus B
  have hd' : (L.power (n : ℤ)).degree = (n : ℤ) := by rw [degree_power,hd,mul_one]
  have hrr := (L.power (n : ℤ)).finrank_of_degree_gt (by rw [hd']; unfold n; omega)
  rw [hp.finrank_natPower ht n,hd'] at hrr
  omega

open scoped RiemannSphere

theorem sphere_of_degree_one (hd : L.degree = 1)
    (h : 1 < finrank ℂ L.sections) : Nonempty (B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :=
  (curveGenus_eq_zero_iff_sphere B).mp (genus_eq_zero_of_degree_one hd h)

end LineCocycle

end ComplexGeometry
