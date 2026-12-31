module

public import ComplexGeometry.Curve.Sphere.LineBundle.DifferentialFrame
public import ComplexGeometry.Curve.SerreDuality.Naturality
public import ComplexGeometry.Curve.Sphere.Residue.Cutoff

/-!
# The residue trace on the Riemann sphere and integration

Let `z` be the affine coordinate. The class of the principal part `dz/z` at
zero has residue trace one. The integral of the density of `-∂̄ρ ∧ dz/z` for
a cutoff `ρ` is `2πi` times that trace.

The computation by hand is as follows. With `ρ = χ(|z|²)` one has
`∂̄ρ = χ'(|z|²) z dz̄`, so `-∂̄ρ ∧ dz/z = -χ' dz̄ ∧ dz = -2i χ' dx ∧ dy`.
In polar coordinates the integral is `-2i · π · ∫ χ'(t) dt = 2πi`. The other
order of the two one-forms changes the sign.

The trace of the class does not depend on the sign of the connecting map,
because the trace is defined through the same map.

It is not proved here that the density represents the class in Dolbeault
cohomology. The theorem compares two numbers.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle TauCeti TauCeti.RiemannSurface

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The point zero in the affine chart. -/
abbrev origin : RiemannSphere := ((0 : ℂ) : RiemannSphere)

/-- The germ of `1/z` at zero, as a principal part for the divisor of `dz`. -/
def logPrincipalPart : LocalPrincipalPart (toWeil differentialDivisor) origin :=
  Submodule.Quotient.mk (meromorphicGerms.coordinate (chartAt ℂ origin origin))⁻¹

open scoped Classical in
/-- The class of the principal part `dz/z` at zero under the connecting map.
It is defined without reference to the trace. -/
def sphereLogClass : (canonicalLine ℂ RiemannSphere).cohomology 1 :=
  divisorCechEquivOfIso differentialDivisor differentialIso 1
    (mittagLefflerConnecting (toWeil differentialDivisor) (DFinsupp.single origin logPrincipalPart))

/-- The differential section corresponding to the identity of the canonical line. -/
def differentialSection : differentialSections (-toWeil differentialDivisor) ⊤ :=
  (differentialSectionsEquivHomOfIso differentialDivisor differentialIso).symm (Hom.identity _)

/-- It is `dz`: its coefficient at every finite point is one. -/
theorem differentialSection_coeff (z : ℂ) :
    oneFormCoefficients RiemannSphere
      (differentialSections.toOneForm (-toWeil differentialDivisor) differentialSection) ↑z = 1 := by
  have h := differentialSectionsEquivHomOfIso_apply differentialDivisor differentialIso
    differentialSection (differentialDivisor_coe z)
  rw [differentialSection,LinearEquiv.apply_symm_apply,differentialIso_coe,div_one] at h
  exact h.symm

theorem residuePairing_logPrincipalPart :
    LocalPrincipalPart.residuePairing (toWeil differentialDivisor) origin logPrincipalPart
      differentialSection = 1 := by
  have hg : differentialSections.toChartGerm (-toWeil differentialDivisor) origin
      differentialSection = 1 := by
    apply Subtype.ext
    rw [differentialSections.coe_toChartGerm]
    refine Germ.coe_eq.mpr (Eventually.of_forall fun z ↦ ?_)
    have h := differentialSection_coeff z
    rw [oneFormCoefficients_apply] at h
    simpa using h
  rw [logPrincipalPart,LocalPrincipalPart.residuePairing_mk,hg,mul_one,
    meromorphicGerms.residue_coordinate_inv]

theorem serreTrace_sphereLogClass : serreTrace RiemannSphere sphereLogClass = 1 := by
  classical
  have h₁ := serreDuality_eq_of_iso differentialDivisor differentialIso
  have h₂ := serreDualityOfIso_apply differentialDivisor differentialIso differentialSection
    (mittagLefflerConnecting (toWeil differentialDivisor) (DFinsupp.single origin logPrincipalPart))
  rw [differentialSection,LinearEquiv.apply_symm_apply] at h₂
  change (canonicalLine ℂ RiemannSphere).serreDuality (Hom.identity _) _ = 1
  rw [h₁]
  refine h₂.trans ?_
  rw [serreDualityPairing_mittagLefflerConnecting,PrincipalParts.residuePairing_single]
  exact residuePairing_logPrincipalPart

/-- Integration of the logarithmic density is `2πi` times the residue trace. -/
theorem sphere_integral_eq_residue_trace (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) (a : ℂ) :
    (∫ z : ℂ, (-2 * Complex.I * a) * Complex.ofReal (deriv χ (‖z‖ ^ 2))) =
      (2 * Complex.ofReal Real.pi * Complex.I) *
        LineCocycle.serreTrace RiemannSphere (a • sphereLogClass) := by
  rw [integral_logarithmic_density (hs.of_le (by simp)) h₀.self_of_nhds h₁ a,map_smul,serreTrace_sphereLogClass,smul_eq_mul,mul_one]

end ComplexGeometry.RiemannSphere
