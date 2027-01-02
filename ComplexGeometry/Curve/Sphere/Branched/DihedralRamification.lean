module
import ComplexGeometry.Curve.Sphere.Branched.DihedralRoots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import ComplexGeometry.Curve.Sphere.Branched.DihedralMap
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.Branched.DihedralOrigin
import ComplexGeometry.Curve.Sphere.LocalMultiplicity

/-! # Ramification of the dihedral sphere map -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

private theorem dihedralQuotient_deriv (n : ℕ) (a : ℂ) (ha : a^n-1 ≠ 0) :
    deriv (fun w : ℂ ↦ (w^n+1)^2/(w^n-1)^2) a =
      (-4 : ℂ) * n * a^(n-1) * (a^n+1) / (a^n-1)^3 := by
  have hden : (a^n-1)^2 ≠ 0 := pow_ne_zero _ ha
  have hnumD : DifferentiableAt ℂ (fun w : ℂ ↦ (w^n+1)^2) a := by fun_prop
  have hdenD : DifferentiableAt ℂ (fun w : ℂ ↦ (w^n-1)^2) a := by fun_prop
  change deriv ((fun w : ℂ ↦ (w^n+1)^2) / (fun w : ℂ ↦ (w^n-1)^2)) a = _
  rw [deriv_div hnumD hdenD hden]
  have hplus : DifferentiableAt ℂ (fun w : ℂ ↦ w^n + 1) a := by fun_prop
  have hminus : DifferentiableAt ℂ (fun w : ℂ ↦ w^n - 1) a := by fun_prop
  rw [deriv_fun_pow hplus 2, deriv_fun_pow hminus 2, deriv_add_const, deriv_sub_const, deriv_pow_field]
  field_simp
  ring
/-- Away from zero, numerator zeros and poles, the map is unramified. -/
theorem dihedralSphereMap_localMultiplicity_regular (n : ℕ) (hn : 0 < n)
    (a : ℂ) (ha : a ≠ 0) (hminus : a^n-1 ≠ 0) (hplus : a^n+1 ≠ 0) :
    localMultiplicity (dihedralSphereMap n) ↑a = 1 := by
  let f : ℂ → ℂ := fun w ↦ (w^n+1)^2/(w^n-1)^2
  have hval : dihedralSphereMap n ↑a = ↑(f a) := dihedralSphereMap_finite n a hminus
  rw [localMultiplicity_sphere_finite_finite _ a (f a) hval]
  have hden : (a^n-1)^2 ≠ 0 := pow_ne_zero _ hminus
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ (w^n+1)^2) a := by fun_prop
  have hdenA : AnalyticAt ℂ (fun w : ℂ ↦ (w^n-1)^2) a := by fun_prop
  have hf : AnalyticAt ℂ f a := hnum.div hdenA hden
  have hfd : deriv f a ≠ 0 := by
    rw [dihedralQuotient_deriv n a hminus]
    have hc : (-4 : ℂ) ≠ 0 := by norm_num
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne'))
        (pow_ne_zero _ ha)) hplus) (pow_ne_zero _ hminus)
  have he : ∀ᶠ w in 𝓝 a, w^n-1 ≠ 0 := by
    have h : AnalyticAt ℂ (fun w : ℂ ↦ w^n-1) a := (analyticAt_id.pow n).sub analyticAt_const
    exact h.continuousAt.eventually_ne hminus
  have hEq : (fun w : ℂ ↦ affine (dihedralSphereMap n ↑w) - f a) =ᶠ[𝓝 a]
      (fun w ↦ f w - f a) := by
    filter_upwards [he] with w hw
    rw [dihedralSphereMap_finite n w hw, affine_coe]
  rw [analyticOrderNatAt, analyticOrderAt_congr hEq,
    hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hfd]
  rfl
private theorem dihedralSphereMap_finite_ne_one (n : ℕ) (a : ℂ)
    (ha : a ≠ 0) (hminus : a^n-1 ≠ 0) : dihedralSphereMap n ↑a ≠ ↑(1 : ℂ) := by
  rw [dihedralSphereMap_finite n a hminus]
  intro h
  have heq : (a^n+1)^2/(a^n-1)^2 = (1 : ℂ) := OnePoint.coe_injective h
  have hd : (a^n-1)^2 ≠ 0 := pow_ne_zero _ hminus
  have hs : (a^n+1)^2 = (a^n-1)^2 := (div_eq_one_iff_eq hd).mp heq
  have hz : (4 : ℂ) * a^n = 0 := by
    calc
      (4 : ℂ) * a^n = (a^n+1)^2 - (a^n-1)^2 := by ring
      _ = 0 := sub_eq_zero.mpr hs
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hz

open scoped Classical in
/-- The local multiplicity is determined by the image in the three distinguished values. -/
theorem dihedralSphereMap_localMultiplicity_all (n : ℕ) (hn : 0 < n) (x : RiemannSphere) :
    localMultiplicity (dihedralSphereMap n) x =
      if dihedralSphereMap n x = ↑(0 : ℂ) then 2
      else if dihedralSphereMap n x = infinity then 2
      else if dihedralSphereMap n x = ↑(1 : ℂ) then n else 1 := by
  classical
  induction x using OnePoint.rec with
  | infty =>
    rw [dihedralSphereMap_infinity, dihedralSphereMap_localMultiplicity_infinity n hn]
    simp
  | coe a =>
    by_cases ha : a = 0
    · subst a
      rw [dihedralSphereMap_zero n hn, dihedralSphereMap_localMultiplicity_zero n hn]
      simp
    by_cases hm : a^n = 1
    · rw [dihedralSphereMap_pole n a hm,
        dihedralSphereMap_localMultiplicity_of_pow_eq_one n hn a hm]
      simp
    by_cases hp : a^n = -1
    · have hd : a^n-1 ≠ 0 := by rw [hp]; norm_num
      have hv : dihedralSphereMap n ↑a = ↑(0 : ℂ) := by
        rw [dihedralSphereMap_finite n a hd, hp]
        norm_num
      rw [hv, dihedralSphereMap_localMultiplicity_of_pow_eq_neg_one n hn a hp]
      simp
    have hd : a^n-1 ≠ 0 := sub_ne_zero.mpr hm
    have hplus : a^n+1 ≠ 0 := by
      intro h
      apply hp
      exact eq_neg_of_add_eq_zero_left h
    have hq0 : dihedralSphereMap n ↑a ≠ ↑(0 : ℂ) := by
      rw [dihedralSphereMap_finite n a hd]
      intro h
      have heq : (a^n+1)^2/(a^n-1)^2 = (0 : ℂ) := OnePoint.coe_injective h
      exact (div_ne_zero (pow_ne_zero _ hplus) (pow_ne_zero _ hd)) heq
    have hqi : dihedralSphereMap n ↑a ≠ infinity := by
      rw [dihedralSphereMap_finite n a hd]
      exact OnePoint.coe_ne_infty _
    have hq1 := dihedralSphereMap_finite_ne_one n a ha hd
    rw [dihedralSphereMap_localMultiplicity_regular n hn a ha hd hplus]
    simp [hq0,hqi,hq1]
end ComplexGeometry
