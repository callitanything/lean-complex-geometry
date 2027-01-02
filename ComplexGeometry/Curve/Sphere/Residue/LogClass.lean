module

public import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
public import ComplexGeometry.Curve.SerreDuality.PrincipalParts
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

The theorem compares two numbers. The class of the density in Dolbeault cohomology is
computed in `ComplexGeometry.Curve.Sphere.Residue.DolbeaultClass`. For the standard
coordinate it is the negative of the class of the principal part.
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
abbrev differentialSection : differentialSections (-toWeil differentialDivisor) ⊤ :=
  identitySection differentialDivisor differentialIso

/-- It is `dz`: its coefficient at every finite point is one. -/
theorem differentialSection_coeff (z : ℂ) :
    oneFormCoefficients RiemannSphere
      (differentialSections.toOneForm (-toWeil differentialDivisor) differentialSection) ↑z = 1 :=
  (oneFormCoefficients_identitySection _ _ (differentialDivisor_coe z)).trans
    (differentialIso_coe z)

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

/-- The logarithmic class is normalized to have residue trace one, as $dz/z$ has
residue one at the origin in the standard coordinate. -/
theorem serreTrace_sphereLogClass : serreTrace RiemannSphere sphereLogClass = 1 := by
  classical
  refine (serreTrace_mittagLeffler differentialDivisor differentialIso _).trans ?_
  rw [PrincipalParts.residuePairing_single]
  exact residuePairing_logPrincipalPart

/-- The integral of the logarithmic density with coefficient `a` is `2πi` times the residue trace of
`a • sphereLogClass`, the class of the principal part `a dz/z`. This agrees with the factor `-2πi`
in `SerreDuality.topTrace_eq_serreTrace`: by `topLogForm_class`, the Dolbeault class of the density
with coefficient one maps to `-sphereLogClass`. -/
theorem sphere_integral_eq_residue_trace (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) (a : ℂ) :
    (∫ z : ℂ, (-2 * Complex.I * a) * Complex.ofReal (deriv χ (‖z‖ ^ 2))) =
      (2 * Complex.ofReal Real.pi * Complex.I) *
        LineCocycle.serreTrace RiemannSphere (a • sphereLogClass) := by
  rw [integral_logarithmic_density (hs.of_le (by simp)) h₀.self_of_nhds h₁ a,map_smul,serreTrace_sphereLogClass,smul_eq_mul,mul_one]

end ComplexGeometry.RiemannSphere
