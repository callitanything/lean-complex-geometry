module

public import ComplexGeometry.Curve.Sphere.Transition
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Picard.Order

/-!
# The canonical class of the projective line

In the two charts the differential with a double pole at infinity
has constant coefficients after twisting by the double point.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

/-- The scalar representing $dz$ after twisting by twice the point at infinity. -/
def differentialValue (p : RiemannSphere) : ℂ := p.elim (-1) (fun _ ↦ 1)

theorem coeff_differential_finite (a : ℂ) {x : RiemannSphere}
    (hx : x ∈ ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).domain
      ((↑a : RiemannSphere), (↑a : RiemannSphere))) :
    ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).coeff
      differentialValue ((↑a : RiemannSphere), (↑a : RiemannSphere)) x = 1 := by
  induction x using OnePoint.rec with
  | infty =>
      have hh := hx.1
      change infinity ∈ (chartAt ℂ (↑a : RiemannSphere)).source at hh
      simp [affine] at hh
  | coe z =>
      have hf := coeff_formValue_finite 0 1 a hx.2
      simp [LineCocycle.coeff, hyperplane, line, formValue] at hf
      simp only [LineCocycle.coeff, tensor, power, canonicalLine, hyperplane, line,
        differentialValue, id_eq]
      rw [transition_affine, hf]
      norm_num

theorem coeff_differential_infinity {x : RiemannSphere}
    (hx : x ∈ ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).domain
      (infinity, infinity)) :
    ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).coeff
      differentialValue (infinity, infinity) x = -1 := by
  induction x using OnePoint.rec with
  | infty =>
      simp [LineCocycle.coeff, tensor, power, canonicalLine, hyperplane, line,
        CurveDivisor.factor, differentialValue, transition_self (mem_chart_source ℂ infinity)]
  | coe z =>
      have hz : z ≠ 0 := by
        have hh := hx.1
        change (↑z : RiemannSphere) ∈ (chartAt ℂ infinity).source at hh
        simpa using hh
      have hf := coeff_formValue_infinity 0 1 hx.2
      simp [LineCocycle.coeff, hyperplane, line, formValue] at hf
      simp only [LineCocycle.coeff, tensor, power, canonicalLine, hyperplane, line,
        differentialValue, id_eq]
      rw [transition_infinity z hz, hf]
      field_simp
      rfl

theorem isTrivial_canonical_tensor_square :
    ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).IsTrivial := by
  let A := (canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)
  have hmem : differentialValue ∈ A.sections := by
    apply A.mem_sections_iff_at_index.mpr
    intro x
    induction x using OnePoint.rec with
    | infty =>
      apply (contMDiffAt_const : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun _ : RiemannSphere ↦ (-1 : ℂ)) infinity).congr_of_eventuallyEq
      filter_upwards [(A.domain (infinity, infinity)).isOpen.mem_nhds (A.mem_domain infinity)] with y hy
      exact coeff_differential_infinity hy
    | coe z =>
      apply (contMDiffAt_const : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun _ : RiemannSphere ↦ (1 : ℂ)) ↑z).congr_of_eventuallyEq
      filter_upwards [(A.domain (↑z, ↑z)).isOpen.mem_nhds (A.mem_domain ↑z)] with y hy
      exact coeff_differential_finite z hy
  refine ⟨⟨differentialValue, hmem⟩, ?_⟩
  intro x
  induction x using OnePoint.rec with
  | infty => simp [differentialValue]
  | coe z => simp [differentialValue]

theorem canonical_picardClass :
    (canonicalLine ℂ RiemannSphere).picardClass = hyperplane.picardClass ^ (-2 : ℤ) := by
  have hh := ((canonicalLine ℂ RiemannSphere).tensor (hyperplane.power 2)).picardClass_eq_one_iff.mpr
    isTrivial_canonical_tensor_square
  rw [picardClass_tensor, hyperplane.picardClass_power] at hh
  calc
    (canonicalLine ℂ RiemannSphere).picardClass =
        ((canonicalLine ℂ RiemannSphere).picardClass * hyperplane.picardClass ^ (2 : ℤ)) *
          hyperplane.picardClass ^ (-2 : ℤ) := by
            rw [mul_assoc, ← zpow_add]; simp
    _ = _ := by rw [hh, one_mul]

end ComplexGeometry.RiemannSphere
