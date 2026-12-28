module

public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Curve.Point.Section
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections

/-!
# Linear forms on the Riemann sphere

Use the line of the point at infinity. The two coefficients of a
linear form switch roles in the reciprocal coordinate.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

def infinityDivisor : Function.locallyFinsupp RiemannSphere ℤ := single infinity 1

theorem infinityDivisor_nonneg : 0 ≤ infinityDivisor := by
  exact single_nonneg.mpr (by norm_num)

/-- The line of degree one in which all linear forms take their values. -/
def hyperplane : LineCocycle ℂ RiemannSphere RiemannSphere := line infinityDivisor

/-- Stored scalar of the section given in the affine chart by a linear polynomial. -/
def formValue (a b : ℂ) (p : RiemannSphere) : ℂ := p.elim a (fun z ↦ a * z + b)

theorem coeff_formValue_finite (a b z : ℂ) {x : RiemannSphere}
    (hx : x ∈ hyperplane.domain (↑z : RiemannSphere)) :
    hyperplane.coeff (formValue a b) (↑z : RiemannSphere) x = formValue a b x := by
  apply coeff_of_eq_zero infinityDivisor (formValue a b) hx
  simp [infinityDivisor, single_apply]

theorem coeff_formValue_infinity (a b : ℂ) {x : RiemannSphere}
    (hx : x ∈ hyperplane.domain infinity) :
    hyperplane.coeff (formValue a b) infinity x = a + b * atInfinity x := by
  induction x using OnePoint.rec with
  | infty => simp [LineCocycle.coeff, hyperplane, line, CurveDivisor.factor, formValue]
  | coe z =>
      have hz : z ≠ 0 := by
        have hh := hx.1
        simpa using hh
      change (line infinityDivisor).coeff (formValue a b) infinity ↑z = _
      rw [coeff_of_ne infinityDivisor (formValue a b) hx (OnePoint.coe_ne_infty z)]
      simp [equation, infinityDivisor, single_apply, curveParameter, formValue]
      field_simp

/-- The section of the point line with the given two coefficients. -/
def linearForm (a b : ℂ) : hyperplane.sections :=
  ⟨formValue a b, by
    apply hyperplane.mem_sections_iff_at_index.mpr
    intro x
    induction x using OnePoint.rec with
    | infty =>
        apply contMDiffAt_infinity_iff.mpr
        have han : AnalyticAt ℂ (fun w : ℂ ↦ a + b * w) 0 := by fun_prop
        apply han.congr
        have hcont : Tendsto (fun w : ℂ ↦ reciprocal ↑w) (𝓝 0) (𝓝 infinity) := by
          have hh : ContinuousAt (fun w : ℂ ↦ reciprocal ↑w) 0 :=
            (continuous_reciprocal.comp OnePoint.continuous_coe).continuousAt
          simpa only [reciprocal_zero] using hh.tendsto
        filter_upwards [hcont.eventually ((hyperplane.domain infinity).isOpen.mem_nhds
          (hyperplane.mem_domain infinity))] with w hw
        change a + b * w = hyperplane.coeff (formValue a b) infinity (reciprocal ↑w)
        rw [coeff_formValue_infinity a b hw]
        change a + b * w = a + b * affine (reciprocal (reciprocal ↑w))
        rw [reciprocal_involutive, affine_coe]
    | coe z =>
        apply contMDiffAt_coe_iff.mpr
        have han : AnalyticAt ℂ (fun w : ℂ ↦ a * w + b) z := by fun_prop
        apply han.congr
        filter_upwards [OnePoint.continuous_coe.continuousAt.tendsto.eventually
          ((hyperplane.domain ↑z).isOpen.mem_nhds (hyperplane.mem_domain ↑z))] with w hw
        change a * w + b = hyperplane.coeff (formValue a b) ↑z ↑w
        rw [coeff_formValue_finite a b z hw]
        rfl
  ⟩

@[simp] theorem linearForm_infinity (a b : ℂ) : (linearForm a b).val infinity = a := by
  rfl

@[simp] theorem linearForm_coe (a b z : ℂ) :
    (linearForm a b).val (↑z : RiemannSphere) = a * z + b := by
  rfl

end ComplexGeometry.RiemannSphere
