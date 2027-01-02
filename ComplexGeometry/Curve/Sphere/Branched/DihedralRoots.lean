module
import ComplexGeometry.Curve.Sphere.Branched.SimpleZeroOrder
import Mathlib.Analysis.Calculus.Deriv.Pow
public import ComplexGeometry.Curve.Sphere.Branched.DihedralMap
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.LocalMultiplicity

/-! # Local multiplicities at zeros and poles of dihedral maps -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

private theorem deriv_pow_add_ne_zero (n : ℕ) (hn : 0 < n) (a c : ℂ) (ha : a ≠ 0) :
    deriv (fun w : ℂ ↦ w^n+c) a ≠ 0 := by
  rw [deriv_add_const, deriv_pow_field]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha)

/-- At a zero of the numerator, the local multiplicity is two. -/
theorem dihedralSphereMap_localMultiplicity_of_pow_eq_neg_one (n : ℕ) (hn : 0 < n)
    (a : ℂ) (ha : a^n = -1) :
    localMultiplicity (dihedralSphereMap n) ↑a = 2 := by
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp [hn.ne'] at ha
  have hden : a^n-1 ≠ 0 := by rw [ha]; norm_num
  have hval : dihedralSphereMap n ↑a = ↑(0 : ℂ) := by
    rw [dihedralSphereMap_finite n a hden, ha]
    norm_num
  rw [localMultiplicity_sphere_finite_finite _ a 0 hval]
  let f : ℂ → ℂ := fun w ↦ w^n+1
  let g : ℂ → ℂ := fun w ↦ w^n-1
  have hf : AnalyticAt ℂ f a := (analyticAt_id.pow n).add analyticAt_const
  have hg : AnalyticAt ℂ g a := (analyticAt_id.pow n).sub analyticAt_const
  have hf0 : f a = 0 := by simp [f,ha]
  have hg0 : g a ≠ 0 := hden
  have hfd : deriv f a ≠ 0 := deriv_pow_add_ne_zero n hn a 1 ha0
  have he : ∀ᶠ w in 𝓝 a, w^n-1 ≠ 0 := hg.continuousAt.eventually_ne hden
  have hEq : (fun w : ℂ ↦ affine (dihedralSphereMap n ↑w) - 0) =ᶠ[𝓝 a]
      (fun w ↦ (f w/g w)^2) := by
    filter_upwards [he] with w hw
    rw [dihedralSphereMap_finite n w hw, affine_coe]
    simp [f,g,div_pow]
  rw [analyticOrderNatAt, analyticOrderAt_congr hEq]
  change analyticOrderNatAt (fun z ↦ (f z/g z)^2) a = 2
  simpa only [div_pow] using
    analyticOrderNatAt_powers_div_of_simple_zero f g a 2 2 hf hg hf0 hfd hg0
/-- At a pole, the local multiplicity is two. -/
theorem dihedralSphereMap_localMultiplicity_of_pow_eq_one (n : ℕ) (hn : 0 < n)
    (a : ℂ) (ha : a^n = 1) :
    localMultiplicity (dihedralSphereMap n) ↑a = 2 := by
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp [hn.ne'] at ha
  rw [localMultiplicity_sphere_finite_infinity _ a (dihedralSphereMap_pole n a ha)]
  let f : ℂ → ℂ := fun w ↦ w^n-1
  let g : ℂ → ℂ := fun w ↦ w^n+1
  have hf : AnalyticAt ℂ f a := (analyticAt_id.pow n).sub analyticAt_const
  have hg : AnalyticAt ℂ g a := (analyticAt_id.pow n).add analyticAt_const
  have hf0 : f a = 0 := by simp [f,ha]
  have hg0 : g a ≠ 0 := by simp [g,ha]
  have hfd : deriv f a ≠ 0 := by
    simpa only [f, sub_eq_add_neg] using deriv_pow_add_ne_zero n hn a (-1) ha0
  have he : ∀ᶠ w in 𝓝 a, w^n+1 ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hEq : (fun w : ℂ ↦ atInfinity (dihedralSphereMap n ↑w)) =ᶠ[𝓝 a]
      (fun w ↦ (f w/g w)^2) := by
    filter_upwards [he] with w hw
    by_cases hd : w^n-1 = 0
    · have hp : w^n = 1 := sub_eq_zero.mp hd
      rw [dihedralSphereMap_pole n w hp, atInfinity_infinity]
      simp [f,g,hp]
    · rw [dihedralSphereMap_finite n w hd, atInfinity_coe, inv_div]
      simp [f,g,div_pow]
  rw [analyticOrderNatAt, analyticOrderAt_congr hEq]
  change analyticOrderNatAt (fun z ↦ (f z/g z)^2) a = 2
  simpa only [div_pow] using
    analyticOrderNatAt_powers_div_of_simple_zero f g a 2 2 hf hg hf0 hfd hg0
end ComplexGeometry
