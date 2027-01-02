module

import ComplexGeometry.Analysis.Lattice.Weierstrass.Uniqueness
public import ComplexGeometry.Analysis.Preparation.AnalyticCoefficients
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Analysis.Preparation.PolynomialOrder

/-!
# Intrinsic degree and uniqueness of Weierstrass preparation
-/

public section

open Filter Polynomial
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F U V : E × ℂ → ℂ} {P Q : E → ℂ[X]} {a : E} {c : ℂ} {d e : ℕ}

theorem IsWeierstrassPolynomialAt.order_eq (hp : IsWeierstrassPolynomialAt P a c d) :
    analyticOrderAt (fun z ↦ (P a).eval z) c = (d : ℕ∞) := by
  rw [hp.central, analyticOrderAt_polynomial_eval ((monic_X_sub_C c).pow d).ne_zero,
    rootMultiplicity_X_sub_C_pow]

theorem IsWeierstrassPolynomialAt.order_eq_of_mul (hp : IsWeierstrassPolynomialAt P a c d)
    (hu : AnalyticAt ℂ U (a,c)) (hun : U (a,c) ≠ 0)
    (he : ∀ᶠ p in 𝓝 (a,c), F p = U p * (P p.1).eval p.2) :
    analyticOrderAt (fun z ↦ F (a,z)) c = (d : ℕ∞) := by
  have ha : AnalyticAt ℂ (fun z ↦ U (a,z)) c :=
    hu.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hh : (fun z ↦ F (a,z)) =ᶠ[𝓝 c] (fun z ↦ U (a,z)) * (fun z ↦ (P a).eval z) :=
    (show Tendsto (fun z ↦ (a,z)) (𝓝 c) (𝓝 (a,c)) from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually he
  rw [analyticOrderAt_congr hh, analyticOrderAt_mul ha (analyticAt_polynomial_eval _ _),
    ha.analyticOrderAt_eq_zero.mpr hun, zero_add, hp.order_eq]

/-- A prepared factorization is unique as a germ, including its degree. -/
theorem weierstrass_preparation_unique [FiniteDimensional ℂ E]
    (hp : IsWeierstrassPolynomialAt P a c d)
    (hu : AnalyticAt ℂ U (a,c)) (hun : U (a,c) ≠ 0)
    (he : ∀ᶠ p in 𝓝 (a,c), F p = U p * (P p.1).eval p.2)
    (hq : IsWeierstrassPolynomialAt Q a c e)
    (hv : AnalyticAt ℂ V (a,c)) (hvn : V (a,c) ≠ 0)
    (he' : ∀ᶠ p in 𝓝 (a,c), F p = V p * (Q p.1).eval p.2) :
    d = e ∧ P =ᶠ[𝓝 a] Q ∧ U =ᶠ[𝓝 (a,c)] V := by
  have hd := hp.order_eq_of_mul hu hun he
  have heq := ENat.natCast_inj.mp (hd.symm.trans (hq.order_eq_of_mul hv hvn he'))
  subst e
  have hf : AnalyticAt ℂ F (a,c) := (hu.mul (hp.analyticAt_eval c)).congr
    (EventuallyEq.symm (show F =ᶠ[𝓝 (a,c)] U * (fun p ↦ (P p.1).eval p.2) from he))
  have hn := hd.trans_ne (ENat.natCast_ne_top _)
  have hr : ∀ᶠ x in 𝓝 a, ((P - Q) x).degree <
      (analyticOrderNatAt (fun z ↦ F (a,z)) c : WithBot ℕ) := by
    rw [analyticOrderNatAt, hd, ENat.toNat_natCast]
    filter_upwards [hp.monic_degree, hq.monic_degree] with x hx hy
    have h1 := (degree_eq_natDegree hx.1.ne_zero).trans (congrArg Nat.cast hx.2)
    have h2 := (degree_eq_natDegree hy.1.ne_zero).trans (congrArg Nat.cast hy.2)
    exact (degree_sub_lt_left (h1.trans h2.symm) hx.1.ne_zero
      (hx.1.leadingCoeff.trans hy.1.leadingCoeff.symm)).trans_eq h1
  have hh : ∀ᶠ p in 𝓝 (a,c), ((P - Q) p.1).eval p.2 = (U⁻¹ - V⁻¹) p * F p := by
    filter_upwards [he, he', hu.continuousAt.eventually_ne hun, hv.continuousAt.eventually_ne hvn]
      with p hp hq hu hv
    rw [Pi.sub_apply, eval_sub, Pi.sub_apply, Pi.inv_apply, Pi.inv_apply, sub_mul,
      show (U p)⁻¹ * F p = (P p.1).eval p.2 by rw [hp, inv_mul_cancel_left₀ hu],
      hq, inv_mul_cancel_left₀ hv]
  obtain ⟨hR,hU⟩ := weierstrass_eq_zero_of_eval_eq_mul hf hn
    ((hu.inv hun).sub (hv.inv hvn)) hr hh
  exact ⟨rfl, hR.mono fun _ h ↦ sub_eq_zero.mp h,
    hU.mono fun _ h ↦ inv_inj.mp (sub_eq_zero.mp h)⟩

end ComplexGeometry
