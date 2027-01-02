module

import ComplexGeometry.Curve.Sphere.Transition
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
import ComplexGeometry.Curve.Divisor.DivisorClass
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# The canonical line of the projective line

The form `dz` has divisor `-2[∞]`. It gives an isomorphism from the line of
that divisor to the canonical line, with coefficient one at finite points.
The canonical class follows from it.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

/-- The coefficients of `dz` in the frames of the divisor line and the canonical line. -/
def differentialValue (p : RiemannSphere) : ℂ := p.elim (-1) (fun _ ↦ 1)

/-- The divisor of `dz`. -/
def differentialDivisor : Function.locallyFinsupp RiemannSphere ℤ :=
  (-2 : ℤ) • infinityDivisor

theorem differentialDivisor_coe (z : ℂ) : differentialDivisor (↑z : RiemannSphere) = 0 := by
  simp [differentialDivisor,infinityDivisor]

private theorem quotient_finite (a : ℂ) {x : RiemannSphere}
    (hK : x ∈ (canonicalLine ℂ RiemannSphere).domain (↑a : RiemannSphere))
    (hL : x ∈ (line differentialDivisor).domain (↑a : RiemannSphere)) :
    (canonicalLine ℂ RiemannSphere).coeff differentialValue (↑a : RiemannSphere) x /
      (line differentialDivisor).factor x (↑a : RiemannSphere) x = 1 := by
  have hf := coeff_of_eq_zero differentialDivisor (fun _ ↦ 1) hL (differentialDivisor_coe a)
  have hf' : (line differentialDivisor).factor x (↑a : RiemannSphere) x = 1 :=
    (mul_one _).symm.trans hf
  rw [hf',div_one]
  induction x using OnePoint.rec with
  | infty =>
    change infinity ∈ (chartAt ℂ (↑a : RiemannSphere)).source at hK
    simp [affine] at hK
  | coe z =>
    change transition ℂ (↑z : RiemannSphere) (↑a : RiemannSphere) (↑z : RiemannSphere) * 1 = 1
    rw [transition_affine,mul_one]

private theorem quotient_infinity {x : RiemannSphere}
    (hK : x ∈ (canonicalLine ℂ RiemannSphere).domain infinity)
    (hL : x ∈ (line differentialDivisor).domain infinity) :
    (canonicalLine ℂ RiemannSphere).coeff differentialValue infinity x /
      (line differentialDivisor).factor x infinity x = -1 := by
  induction x using OnePoint.rec with
  | infty =>
    change transition ℂ infinity infinity infinity * (-1) /
      CurveDivisor.factor _ infinity infinity infinity = -1
    rw [transition_self (mem_chart_source ℂ infinity)]
    simp [CurveDivisor.factor]
  | coe z =>
    have hz : z ≠ 0 := by
      change (↑z : RiemannSphere) ∈ (chartAt ℂ infinity).source at hK
      simpa using hK
    have hf := coeff_of_ne differentialDivisor (fun _ ↦ 1) hL (OnePoint.coe_ne_infty z)
    have hf' : (line differentialDivisor).factor (↑z : RiemannSphere) infinity ↑z =
        equation differentialDivisor infinity ↑z * 1 := (mul_one _).symm.trans hf
    have he : equation differentialDivisor infinity (↑z : RiemannSphere) = z ^ 2 := by
      simp [equation,differentialDivisor,infinityDivisor,curveParameter]
    rw [hf',he]
    change transition ℂ (↑z : RiemannSphere) infinity (↑z : RiemannSphere) * 1 / (z ^ 2 * 1) = -1
    rw [transition_infinity z hz]
    field_simp

/-- The isomorphism given by `dz`. -/
def differentialIso : (line differentialDivisor).Iso (canonicalLine ℂ RiemannSphere) where
  hom := ⟨differentialValue,by
    apply ((line differentialDivisor).mem_hom_iff_at_index (canonicalLine ℂ RiemannSphere)).mpr
    intro x
    induction x using OnePoint.rec with
    | infty =>
      apply (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((canonicalLine ℂ RiemannSphere).domain infinity).isOpen.mem_nhds
          ((canonicalLine ℂ RiemannSphere).mem_domain infinity),
        ((line differentialDivisor).domain infinity).isOpen.mem_nhds
          ((line differentialDivisor).mem_domain infinity)] with y h₁ h₂
      exact quotient_infinity h₁ h₂
    | coe z =>
      apply (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((canonicalLine ℂ RiemannSphere).domain (↑z : RiemannSphere)).isOpen.mem_nhds
          ((canonicalLine ℂ RiemannSphere).mem_domain ↑z),
        ((line differentialDivisor).domain (↑z : RiemannSphere)).isOpen.mem_nhds
          ((line differentialDivisor).mem_domain ↑z)] with y h₁ h₂
      exact quotient_finite z h₁ h₂⟩
  ne_zero x := by
    change differentialValue x ≠ 0
    induction x using OnePoint.rec with
    | infty => simp [differentialValue]
    | coe z => simp [differentialValue]

theorem differentialIso_coe (z : ℂ) : differentialIso.hom.val (↑z : RiemannSphere) = 1 := rfl

theorem canonical_picardClass :
    (canonicalLine ℂ RiemannSphere).picardClass = hyperplane.picardClass ^ (-2 : ℤ) :=
  differentialIso.picardClass_eq.symm.trans (picardClass_zsmul infinityDivisor (-2))

theorem isTrivial_canonical_tensor_square :
    ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).IsTrivial := by
  rw [← picardClass_eq_one_iff,picardClass_tensor,picardClass_power,canonical_picardClass,
    ← zpow_add]
  simp

end ComplexGeometry.RiemannSphere
