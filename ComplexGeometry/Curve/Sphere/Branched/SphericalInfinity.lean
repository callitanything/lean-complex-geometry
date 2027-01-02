module
import Mathlib.Tactic.FieldSimp
public import ComplexGeometry.Curve.Sphere.Branched.SphereFraction
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Curve.Sphere.LocalMultiplicity
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Reversed quotients at the point at infinity -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- An analytic quotient in the infinity chart completes the finite-point gluing. -/
theorem contMDiff_sphereFractionMap_of_analytic_infinity (f g u v : ℂ → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (hcop : ∀ z, f z ≠ 0 ∨ g z ≠ 0) (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (hv0 : v 0 ≠ 0)
    (he : ∀ᶠ (w : ℂ) in 𝓝 0, sphereFractionMap f g (reciprocal ↑w) = ↑(u w/v w : ℂ)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (sphereFractionMap f g) := by
  apply contMDiff_sphereFractionMap f g hf hg hcop
  let r : ℂ → ℂ := fun w ↦ u w / v w
  have hr : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ r 0 := (hu.div hv hv0).contDiffAt.contMDiffAt
  have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ affine.symm (r 0) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑(0 : ℂ) : RiemannSphere)) (mem_univ _)
  refine ⟨fun w ↦ ↑(r w), ?_, ?_⟩
  · change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affine.symm ∘ r) 0
    exact hi.comp 0 hr
  · exact he

/-- A nonvanishing analytic factor gives the local multiplicity at infinity. -/
theorem sphereFractionMap_infinity_order_of_local_factor (f g u : ℂ → ℂ) (j : ℕ)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (he : ∀ᶠ (w : ℂ) in 𝓝 0,
      affine (sphereFractionMap f g (reciprocal ↑w)) - 1 = w^j*u w) :
    localMultiplicity (sphereFractionMap f g) infinity = j := by
  rw [localMultiplicity_sphere_infinity_finite _ 1 (sphereFractionMap_infinity f g)]
  apply analyticOrderNatAt_of_local_factor _ u 0 j hu hu0
  filter_upwards [he] with w hw
  simpa using hw

/-- An algebraic identity and two reversals describe the map near infinity. -/
theorem sphereFractionMap_infinity_expression_of_identity
    (t h f H F : ℂ → ℂ) (j dh df : ℕ) (c : ℂ) (hj : 0 < j)
    (hdeg : 3 * dh = j * (df + 1))
    (hi : ∀ z, h z ^ 3 - t z ^ 2 = c * f z ^ j)
    (hh : ∀ w : ℂ, w ≠ 0 → h w⁻¹ = H w / w ^ dh)
    (hf : ∀ w : ℂ, w ≠ 0 → f w⁻¹ = F w / w ^ df)
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 ≠ 0) :
    ∀ᶠ (w : ℂ) in 𝓝 0,
      sphereFractionMap (fun z ↦ (t z)^2) (fun z ↦ (h z)^3) (reciprocal ↑w) =
        ↑(1 - c * w ^ j * F w ^ j / H w ^ 3 : ℂ) := by
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), H w ≠ 0 := hH.continuousAt.eventually_ne hH0
  filter_upwards [he] with w hwH
  by_cases hw : w = 0
  · subst w
    simp [sphereFractionMap_infinity,zero_pow (Nat.ne_of_gt hj)]
  · have hwH' : h w⁻¹ ≠ 0 := by
      rw [hh w hw]
      exact div_ne_zero hwH (pow_ne_zero _ hw)
    rw [reciprocal_coe hw,sphereFractionMap_coe,
      sphereFraction_finite (fun z ↦ (t z)^2) (fun z ↦ (h z)^3)
        (show (fun z : ℂ ↦ (h z)^3) w⁻¹ ≠ 0 from pow_ne_zero _ hwH')]
    apply congrArg (fun y : ℂ ↦ (↑y : RiemannSphere))
    have hid := hi w⁻¹
    rw [hh w hw,hf w hw] at hid
    simp only [div_pow,← pow_mul] at hid
    have heq : dh * 3 = df * j + j := by simpa [mul_add,mul_comm] using hdeg
    rw [heq,pow_add] at hid
    rw [hh w hw]
    field_simp at hid ⊢
    rw [← pow_mul,heq,pow_add]
    linear_combination -hid

/-- The infinity expression has an analytic nonvanishing local factor. -/
theorem sphereFractionMap_infinity_factor_of_identity
    (t h f H F : ℂ → ℂ) (j dh df : ℕ) (c : ℂ) (hj : 0 < j) (hc : c ≠ 0)
    (hdeg : 3 * dh = j * (df + 1))
    (hi : ∀ z, h z ^ 3 - t z ^ 2 = c * f z ^ j)
    (hh : ∀ w : ℂ, w ≠ 0 → h w⁻¹ = H w / w ^ dh)
    (hf : ∀ w : ℂ, w ≠ 0 → f w⁻¹ = F w / w ^ df)
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 ≠ 0)
    (hF : AnalyticAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ (w : ℂ) in 𝓝 0,
        sphereFractionMap (fun z ↦ (t z)^2) (fun z ↦ (h z)^3) (reciprocal ↑w) =
          ↑(1 + w ^ j * u w : ℂ) := by
  let u : ℂ → ℂ := fun w ↦ -c * F w ^ j / H w ^ 3
  have hu : AnalyticAt ℂ u 0 := (analyticAt_const.mul (hF.pow j)).div (hH.pow 3) (pow_ne_zero 3 hH0)
  have hu0 : u 0 ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero j hF0)) (pow_ne_zero 3 hH0)
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [sphereFractionMap_infinity_expression_of_identity t h f H F j dh df c hj hdeg hi hh hf hH hH0] with w hw
  rw [hw]
  apply congrArg (fun z : ℂ ↦ (↑z : RiemannSphere))
  dsimp [u]
  ring

/-- An analytic local factor gives both holomorphicity at infinity and the order there. -/
theorem sphereFractionMap_infinity_of_factor (t h : ℂ → ℂ) (j : ℕ) (u : ℂ → ℂ)
    (ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ t) (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ h)
    (hcop : ∀ z, t z ^ 2 ≠ 0 ∨ h z ^ 3 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (he : ∀ᶠ (w : ℂ) in 𝓝 0,
      sphereFractionMap (fun z ↦ (t z)^2) (fun z ↦ (h z)^3) (reciprocal ↑w) =
        ↑(1 + w ^ j * u w : ℂ)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (sphereFractionMap (fun z ↦ (t z)^2) (fun z ↦ (h z)^3)) ∧
      localMultiplicity (sphereFractionMap (fun z ↦ (t z)^2) (fun z ↦ (h z)^3)) infinity = j := by
  constructor
  · apply contMDiff_sphereFractionMap_of_analytic_infinity _ _ (fun w ↦ 1 + w ^ j * u w) (fun _ ↦ 1)
      (ht.pow 2) (hh.pow 3) hcop (analyticAt_const.add ((analyticAt_id.pow j).mul hu)) analyticAt_const (by norm_num)
    filter_upwards [he] with w hw
    simpa using hw
  · apply sphereFractionMap_infinity_order_of_local_factor _ _ u j hu hu0
    filter_upwards [he] with w hw
    rw [hw,affine_coe]
    ring

end ComplexGeometry
