module

public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Curve.Divisor.DivisorDegree
import ComplexGeometry.Curve.Point.Powers
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Point.Section
import ComplexGeometry.LineBundle.Picard.Order

/-!
# A section for each point of the projective line

Every point gives a simple zero of a section of the same line. Its
partner can be chosen to avoid that zero, including at infinity.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

def pointSection (p : RiemannSphere) : hyperplane.sections :=
  p.elim (canonicalSection infinityDivisor infinityDivisor_nonneg)
    (fun z ↦ linearForm 1 (-z))

theorem pointSection_isPointSection (p : RiemannSphere) :
    IsPointSection (pointSection p) p := by
  induction p using OnePoint.rec with
  | infty =>
      constructor
      · change (line infinityDivisor).vanishingOrder
          (canonicalSection infinityDivisor infinityDivisor_nonneg) infinity = 1
        rw [vanishingOrder_canonicalSection]
        simp [infinityDivisor, single_apply]
      · intro x hx
        change (canonicalSection infinityDivisor infinityDivisor_nonneg).val x ≠ 0
        rw [canonicalSection_apply]
        simp [infinityDivisor, single_apply, hx]
  | coe z =>
      constructor
      · change curveOrderAt (hyperplane.coeff (formValue 1 (-z)) ↑z) ↑z = 1
        have he : hyperplane.coeff (formValue 1 (-z)) ↑z =ᶠ[𝓝 (↑z : RiemannSphere)]
            curveParameter ↑z := by
          filter_upwards [(hyperplane.domain ↑z).isOpen.mem_nhds
            (hyperplane.mem_domain ↑z)] with x hx
          rw [coeff_formValue_finite 1 (-z) z hx]
          have hxfinite : x ≠ infinity := by
            have hh := hx.1
            simpa [hyperplane, line, CurveDivisor.domain, affine] using hh
          induction x using OnePoint.rec with
          | infty => exact (hxfinite rfl).elim
          | coe w => simp [formValue, curveParameter, sub_eq_add_neg]
        rw [curveOrderAt_congr he, curveOrderAt_curveParameter]
      · intro x hx
        induction x using OnePoint.rec with
        | infty =>
            change (linearForm 1 (-z)).val infinity ≠ 0
            simp
        | coe w =>
            have hw : w ≠ z := by simpa using hx
            change (linearForm 1 (-z)).val ↑w ≠ 0
            simpa [sub_eq_add_neg] using sub_ne_zero.mpr hw

theorem pointSection_ne_zero_iff (p x : RiemannSphere) :
    (pointSection p).val x ≠ 0 ↔ x ≠ p := by
  constructor
  · intro hx hxp
    subst x
    exact hx (pointSection_isPointSection p).at_point
  · exact (pointSection_isPointSection p).away x

theorem hyperplane_finrank_power (n : ℤ) :
    Module.finrank ℂ (hyperplane.power n).sections = (n + 1).toNat := by
  exact (pointSection_isPointSection infinity).finrank_power
    (t := pointSection (↑(0 : ℂ))) ((pointSection_ne_zero_iff _ _).mpr (OnePoint.infty_ne_coe 0)) n

theorem divisor_picardClass (D : Function.locallyFinsupp RiemannSphere ℤ) :
    (line D).picardClass = hyperplane.picardClass ^ degree D := by
  apply picardClass_eq_pow_degree
  intro b
  exact (pointSection_isPointSection b).picardClass_eq

theorem divisor_finrank (D : Function.locallyFinsupp RiemannSphere ℤ) :
    Module.finrank ℂ (line D).sections = (degree D + 1).toNat := by
  obtain ⟨e⟩ := (picardClass_eq_iff (line D) (hyperplane.power (degree D))).mp (by
    rw [divisor_picardClass, picardClass_power])
  rw [e.finrank_eq, hyperplane_finrank_power]

end ComplexGeometry.RiemannSphere
