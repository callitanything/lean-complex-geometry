module
public import ComplexGeometry.Curve.Sphere.Branched.SphereFraction
import ComplexGeometry.Curve.Sphere.LocalMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # Local multiplicities of quotients with a simple zero -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- A simple zero raised to a power has that order after division by a nonzero power. -/
theorem analyticOrderNatAt_powers_div_of_simple_zero (f g : ℂ → ℂ) (a : ℂ) (k j : ℕ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hf0 : f a = 0)
    (hfd : deriv f a ≠ 0) (hg0 : g a ≠ 0) :
    analyticOrderNatAt (fun z ↦ f z^k / g z^j) a = k := by
  have hf1 : analyticOrderAt f a = 1 := hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hfd
  have hg' : AnalyticAt ℂ ((g ^ j)⁻¹) a := (hg.pow j).inv (pow_ne_zero _ hg0)
  have hg1 : analyticOrderAt ((g ^ j)⁻¹) a = 0 :=
    hg'.analyticOrderAt_eq_zero.mpr (inv_ne_zero (pow_ne_zero _ hg0))
  change (analyticOrderAt (f^k * ((g^j)⁻¹)) a).toNat = k
  rw [analyticOrderAt_mul (hf.pow k) hg', analyticOrderAt_pow hf, hf1, hg1]
  simp
/-- At a simple numerator zero, the local multiplicity is the numerator exponent. -/
theorem sphereFractionMap_localMultiplicity_zero_of_simple (f g : ℂ → ℂ) (a : ℂ) (k j : ℕ)
    (hk : 0 < k) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hf0 : f a = 0)
    (hfd : deriv f a ≠ 0) (hg0 : g a ≠ 0) :
    localMultiplicity (sphereFractionMap (fun z ↦ (f z)^k) (fun z ↦ (g z)^j)) ↑a = k := by
  have hval : sphereFractionMap (fun z ↦ (f z)^k) (fun z ↦ (g z)^j) ↑a = ↑(0 : ℂ) := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ (f z)^k) (fun z ↦ (g z)^j) (show (fun z : ℂ ↦ (g z)^j) a ≠ 0 from pow_ne_zero j hg0)]
    simp [hf0, hk.ne']
  rw [localMultiplicity_sphere_finite_finite _ a 0 hval]
  have he : ∀ᶠ z in 𝓝 a, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hEq : (fun w : ℂ ↦ affine (sphereFractionMap (fun z ↦ (f z)^k) (fun z ↦ (g z)^j) ↑w) - 0) =ᶠ[𝓝 a]
      (fun w ↦ f w^k / g w^j) := by
    filter_upwards [he] with w hw
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ (f z)^k) (fun z ↦ (g z)^j) (show (fun z : ℂ ↦ (g z)^j) w ≠ 0 from pow_ne_zero j hw), affine_coe]
    simp
  rw [analyticOrderNatAt, analyticOrderAt_congr hEq]
  change analyticOrderNatAt (fun z ↦ f z^k / g z^j) a = k
  exact analyticOrderNatAt_powers_div_of_simple_zero f g a k j hf hg hf0 hfd hg0

/-- At a simple denominator zero, the local multiplicity is the denominator exponent. -/
theorem sphereFractionMap_localMultiplicity_pole_of_simple (f g : ℂ → ℂ) (a : ℂ) (k j : ℕ)
    (hk : 0 < k) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hf0 : f a = 0)
    (hfd : deriv f a ≠ 0) (hg0 : g a ≠ 0) :
    localMultiplicity (sphereFractionMap (fun z ↦ (g z)^j) (fun z ↦ (f z)^k)) ↑a = k := by
  have hval : sphereFractionMap (fun z ↦ (g z)^j) (fun z ↦ (f z)^k) ↑a = infinity := by
    rw [sphereFractionMap_coe, sphereFraction_infinity]
    simp [hf0, hk.ne']
  rw [localMultiplicity_sphere_finite_infinity _ a hval]
  have he : ∀ᶠ z in 𝓝 a, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hEq : (fun w : ℂ ↦ atInfinity (sphereFractionMap (fun z ↦ (g z)^j) (fun z ↦ (f z)^k) ↑w)) =ᶠ[𝓝 a]
      (fun w ↦ f w^k / g w^j) := by
    filter_upwards [he] with w hw
    rw [sphereFractionMap_coe, sphereFraction_reciprocal (fun z ↦ (g z)^j) (fun z ↦ (f z)^k) (show (fun z : ℂ ↦ (g z)^j) w ≠ 0 from pow_ne_zero j hw)]
    change affine (reciprocal (reciprocal ↑((f w)^k/(g w)^j))) = _
    rw [reciprocal_involutive, affine_coe]
  rw [analyticOrderNatAt, analyticOrderAt_congr hEq]
  change analyticOrderNatAt (fun z ↦ f z^k / g z^j) a = k
  exact analyticOrderNatAt_powers_div_of_simple_zero f g a k j hf hg hf0 hfd hg0
end ComplexGeometry
