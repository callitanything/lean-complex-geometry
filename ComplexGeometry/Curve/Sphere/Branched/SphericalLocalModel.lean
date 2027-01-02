module
import ComplexGeometry.Curve.Sphere.Branched.SimpleZeroOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow
public import ComplexGeometry.Curve.Sphere.Branched.SphereFraction
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.LocalMultiplicity

/-! # Local ramification for the spherical three-value model -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- The three factors of the spherical model cannot vanish simultaneously in pairs. -/
theorem spherical_factors_pairwise_ne (t h f c : ℂ) (j : ℕ)
    (hj : 0 < j) (hc : c ≠ 0) (hcop : h ≠ 0 ∨ f ≠ 0)
    (hmain : h^3 - t^2 = c * f^j) :
    (h = 0 → t ≠ 0 ∧ f ≠ 0) ∧
    (t = 0 → h ≠ 0 ∧ f ≠ 0) ∧
    (f = 0 → h ≠ 0 ∧ t ≠ 0) := by
  have hht : h = 0 → t ≠ 0 ∧ f ≠ 0 := by
    intro hh
    have hf : f ≠ 0 := hcop.resolve_left (not_not.mpr hh)
    refine ⟨?_,hf⟩
    intro ht
    have hz : c * f^j = 0 := by simpa [hh,ht] using hmain.symm
    exact (mul_ne_zero hc (pow_ne_zero _ hf)) hz
  have hfh : f = 0 → h ≠ 0 ∧ t ≠ 0 := by
    intro hf
    have hh : h ≠ 0 := hcop.resolve_right (not_not.mpr hf)
    refine ⟨hh,?_⟩
    intro ht
    have hz : h^3 = 0 := by simpa [hf,ht,hj.ne'] using hmain
    exact (pow_ne_zero _ hh) hz
  refine ⟨hht, ?_, hfh⟩
  intro ht
  refine ⟨?_,?_⟩
  · intro hh
    exact (hht hh).1 ht
  · intro hf
    exact (hfh hf).2 ht


/-- The two derivative identities imply simplicity of all three factors. -/
theorem spherical_simple_factors (t h f dt dh df c : ℂ) (j : ℕ)
    (hj : 0 < j) (hc : c ≠ 0) (hcop : h ≠ 0 ∨ f ≠ 0)
    (hmain : h^3 - t^2 = c * f^j)
    (hder1 : 3*dh*f - (j : ℂ)*h*df = (j : ℂ)*t)
    (hder2 : 2*dt*h - 3*t*dh = (j : ℂ)*c*f^(j-1)) :
    (h = 0 → dh ≠ 0) ∧ (t = 0 → dt ≠ 0) ∧ (f = 0 → df ≠ 0) := by
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  obtain ⟨hht,hth,hfh⟩ := spherical_factors_pairwise_ne t h f c j hj hc hcop hmain
  refine ⟨?_,?_,?_⟩
  · intro hh hdh
    have hz : (j : ℂ)*t = 0 := by simpa [hh,hdh] using hder1.symm
    exact (mul_ne_zero hj0 (hht hh).1) hz
  · intro ht hdt
    have hz : (j : ℂ)*c*f^(j-1) = 0 := by simpa [ht,hdt] using hder2.symm
    exact (mul_ne_zero (mul_ne_zero hj0 hc) (pow_ne_zero _ (hth ht).2)) hz
  · intro hf hdf
    have hz : (j : ℂ)*t = 0 := by simpa [hf,hdf] using hder1.symm
    exact (mul_ne_zero hj0 (hfh hf).2) hz

/-- The first polynomial identity determines the multiplicity over one. -/
theorem sphereFractionMap_one_order_of_identity (t h f : ℂ → ℂ) (a : ℂ)
    (j : ℕ) (c : ℂ) (hj : 0 < j) (hc : c ≠ 0)
    (hf : AnalyticAt ℂ f a) (hh : AnalyticAt ℂ h a)
    (hf0 : f a = 0) (hfd : deriv f a ≠ 0) (hh0 : h a ≠ 0)
    (hid : ∀ᶠ z in 𝓝 a, h z^3-t z^2 = c*f z^j) :
    localMultiplicity (sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3)) ↑a = j := by
  have hd : h a^3 ≠ 0 := pow_ne_zero _ hh0
  have hta : t a^2 = h a^3 := by
    have hid0 := hid.self_of_nhds
    simp [hf0,hj.ne'] at hid0
    exact (sub_eq_zero.mp hid0).symm
  have hval : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a = ↑(1 : ℂ) := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3) (show (fun z : ℂ ↦ h z^3) a ≠ 0 from hd)]
    simp [hta,hd]
  rw [localMultiplicity_sphere_finite_finite _ a 1 hval]
  have he : ∀ᶠ z in 𝓝 a, h z ≠ 0 := hh.continuousAt.eventually_ne hh0
  have heq : (fun w : ℂ ↦ affine (sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑w) - 1) =ᶠ[𝓝 a]
      (fun w ↦ -c * (f w^j / h w^3)) := by
    filter_upwards [he,hid] with w hw hwid
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3) (show (fun z : ℂ ↦ h z^3) w ≠ 0 from pow_ne_zero _ hw), affine_coe]
    field_simp
    linear_combination -hwid
  rw [analyticOrderNatAt, analyticOrderAt_congr heq]
  change analyticOrderNatAt (fun w ↦ -c * (f w^j / h w^3)) a = j
  have han : AnalyticAt ℂ (fun w ↦ f w^j / h w^3) a := (hf.pow j).div (hh.pow 3) hd
  rw [analyticOrderNatAt_fun_const_mul han (neg_ne_zero.mpr hc)]
  exact analyticOrderNatAt_powers_div_of_simple_zero f h a j 3 hf hh hf0 hfd hh0

/-- The derivative identity proves unramifiedness away from the three factors. -/
theorem sphereFractionMap_other_order_of_identity (t h f : ℂ → ℂ) (a : ℂ)
    (j : ℕ) (c : ℂ) (hj : 0 < j) (hc : c ≠ 0)
    (ht : AnalyticAt ℂ t a) (hh : AnalyticAt ℂ h a)
    (ht0 : t a ≠ 0) (hh0 : h a ≠ 0) (hf0 : f a ≠ 0)
    (hid : 2*deriv t a*h a - 3*t a*deriv h a = (j : ℂ)*c*(f a)^(j-1)) :
    localMultiplicity (sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3)) ↑a = 1 := by
  let v : ℂ → ℂ := fun z ↦ t z^2 / h z^3
  have hd : h a^3 ≠ 0 := pow_ne_zero _ hh0
  have hval : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a = ↑(v a) := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3) (show (fun z : ℂ ↦ h z^3) a ≠ 0 from hd)]
  rw [localMultiplicity_sphere_finite_finite _ a (v a) hval]
  have hv : AnalyticAt ℂ v a := (ht.pow 2).div (hh.pow 3) hd
  have hder : deriv v a ≠ 0 := by
    change deriv ((t^2)/(h^3)) a ≠ 0
    rw [deriv_div (ht.pow 2).differentiableAt (hh.pow 3).differentiableAt hd,
      deriv_pow ht.differentiableAt 2, deriv_pow hh.differentiableAt 3]
    have heq : (2 : ℂ) * t a ^ (2-1) * deriv t a * h a ^ 3 -
        t a ^ 2 * (3 * h a ^ (3-1) * deriv h a) =
        h a^2 * t a * (2*deriv t a*h a - 3*t a*deriv h a) := by ring
    simp only [Pi.pow_apply, Nat.cast_ofNat] at *
    rw [heq,hid]
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hh0) ht0)
      (mul_ne_zero (mul_ne_zero hj0 hc) (pow_ne_zero _ hf0))) (pow_ne_zero _ hd)
  have he : ∀ᶠ z in 𝓝 a, h z ≠ 0 := hh.continuousAt.eventually_ne hh0
  have heq : (fun w : ℂ ↦ affine (sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑w) - v a) =ᶠ[𝓝 a]
      (fun w ↦ v w - v a) := by
    filter_upwards [he] with w hw
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
      (show (fun z : ℂ ↦ h z^3) w ≠ 0 from pow_ne_zero _ hw), affine_coe]
  rw [analyticOrderNatAt, analyticOrderAt_congr heq,
    hv.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder]
  rfl

open scoped Classical in
/-- The identities determine the local multiplicity of the quotient at a finite point. -/
theorem sphereFractionMap_spherical_localMultiplicity (t h f : ℂ → ℂ) (a : ℂ)
    (j : ℕ) (c : ℂ) (hj : 0 < j) (hc : c ≠ 0)
    (ht : AnalyticAt ℂ t a) (hh : AnalyticAt ℂ h a) (hf : AnalyticAt ℂ f a)
    (hcop : h a ≠ 0 ∨ f a ≠ 0)
    (hid : ∀ᶠ z in 𝓝 a, h z^3-t z^2 = c*f z^j)
    (hd1 : 3*deriv h a*f a - (j : ℂ)*h a*deriv f a = (j : ℂ)*t a)
    (hd2 : 2*deriv t a*h a - 3*t a*deriv h a = (j : ℂ)*c*(f a)^(j-1)) :
    let q := sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3)
    localMultiplicity q ↑a = if q ↑a = ↑(0 : ℂ) then 2
      else if q ↑a = infinity then 3 else if q ↑a = ↑(1 : ℂ) then j else 1 := by
  dsimp only
  have hp := spherical_factors_pairwise_ne (t a) (h a) (f a) c j hj hc hcop hid.self_of_nhds
  have hs := spherical_simple_factors (t a) (h a) (f a) (deriv t a) (deriv h a)
    (deriv f a) c j hj hc hcop hid.self_of_nhds hd1 hd2
  by_cases ht0 : t a = 0
  · have hh0 := hp.2.1 ht0 |>.1
    have hv : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a = ↑(0 : ℂ) := by
      rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
        (show (fun z : ℂ ↦ h z^3) a ≠ 0 from pow_ne_zero _ hh0)]
      simp [ht0]
    rw [hv]
    simp only [ite_true]
    exact sphereFractionMap_localMultiplicity_zero_of_simple t h a 2 3 (by decide) ht hh ht0 (hs.2.1 ht0) hh0
  by_cases hh0 : h a = 0
  · have hval : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a = infinity := by
      rw [sphereFractionMap_coe, sphereFraction_infinity]
      simp [hh0]
    rw [hval]
    simp only [OnePoint.infty_ne_coe, ite_false, ite_true]
    exact sphereFractionMap_localMultiplicity_pole_of_simple h t a 3 2 (by decide) hh ht hh0 (hs.1 hh0) ht0
  by_cases hf0 : f a = 0
  · have hval : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a = ↑(1 : ℂ) := by
      have heq : t a^2 = h a^3 := by
        have hid0 := hid.self_of_nhds
        simp [hf0,hj.ne'] at hid0
        exact (sub_eq_zero.mp hid0).symm
      rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
        (show (fun z : ℂ ↦ h z^3) a ≠ 0 from pow_ne_zero _ hh0)]
      simp [heq, pow_ne_zero _ hh0]
    rw [hval]
    simp
    exact sphereFractionMap_one_order_of_identity t h f a j c hj hc hf hh hf0 (hs.2.2 hf0) hh0 hid
  have hd : h a^3 ≠ 0 := pow_ne_zero _ hh0
  have hq0 : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a ≠ ↑(0 : ℂ) := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
      (show (fun z : ℂ ↦ h z^3) a ≠ 0 from hd)]
    intro hh'
    have heq : t a^2/h a^3 = (0 : ℂ) := OnePoint.coe_injective hh'
    exact (div_ne_zero (pow_ne_zero _ ht0) hd) heq
  have hqi : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a ≠ infinity := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
      (show (fun z : ℂ ↦ h z^3) a ≠ 0 from hd)]
    exact OnePoint.coe_ne_infty _
  have hq1 : sphereFractionMap (fun z ↦ t z^2) (fun z ↦ h z^3) ↑a ≠ ↑(1 : ℂ) := by
    rw [sphereFractionMap_coe, sphereFraction_finite (fun z ↦ t z^2) (fun z ↦ h z^3)
      (show (fun z : ℂ ↦ h z^3) a ≠ 0 from hd)]
    intro hh'
    have heq : t a^2/h a^3 = (1 : ℂ) := OnePoint.coe_injective hh'
    have ht_h : t a^2 = h a^3 := (div_eq_one_iff_eq hd).mp heq
    have hzero : c*f a^j = 0 := by rw [← hid.self_of_nhds, ht_h, sub_self]
    exact (mul_ne_zero hc (pow_ne_zero _ hf0)) hzero
  simp only [hq0,hqi,hq1,ite_false]
  exact sphereFractionMap_other_order_of_identity t h f a j c hj hc ht hh ht0 hh0 hf0 hd2
end ComplexGeometry
