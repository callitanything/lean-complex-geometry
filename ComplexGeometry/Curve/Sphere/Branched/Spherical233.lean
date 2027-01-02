module
import ComplexGeometry.Curve.Sphere.Branched.SphericalInfinity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import ComplexGeometry.Curve.Sphere.Charts
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Curve.Sphere.Branched.SphericalLocalModel
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # The spherical map of type (2,3,3) -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- The numerator factor of the spherical map. -/
def spherical233T (z : ℂ) : ℂ := (z^3)^2 - 20*z^3 - 8
/-- The denominator factor of the spherical map. -/
def spherical233H (z : ℂ) : ℂ := z*(z^3+8)
/-- The factor controlling the fiber over one. -/
def spherical233F (z : ℂ) : ℂ := z^3-1

/-- The explicit numerator factor. -/
theorem spherical233T_apply (z : ℂ) : spherical233T z = (z^3)^2 - 20*z^3 - 8 := by rfl

/-- The explicit denominator factor. -/
theorem spherical233H_apply (z : ℂ) : spherical233H z = z*(z^3+8) := by rfl

/-- The explicit factor over one. -/
theorem spherical233F_apply (z : ℂ) : spherical233F z = z^3-1 := by rfl

/-- The polynomial identity relating the three factors. -/
theorem spherical233_identity (z : ℂ) :
    (spherical233H z)^3 - (spherical233T z)^2 = 64 * (spherical233F z)^3 := by
  dsimp [spherical233T,spherical233H,spherical233F]
  ring

/-- The derivative identities used to compute the local multiplicities. -/
theorem spherical233_derivatives (z : ℂ) :
    3*deriv spherical233H z*spherical233F z - 3*spherical233H z*deriv spherical233F z = 3*spherical233T z ∧
    2*deriv spherical233T z*spherical233H z - 3*spherical233T z*deriv spherical233H z = 3*64*(spherical233F z)^2 := by
  have ht : deriv spherical233T z = 6*z^5-60*z^2 := by
    change deriv (fun w : ℂ ↦ (w^3)^2 - 20*w^3 - 8) z = _
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
    ring
  have hh : deriv spherical233H z = 4*z^3+8 := by
    change deriv (fun w : ℂ ↦ w*(w^3+8)) z = _
    simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_add]
    ring
  have hf : deriv spherical233F z = 3*z^2 := by
    change deriv (fun w : ℂ ↦ w^3-1) z = _
    simp
  rw [ht,hh,hf]
  dsimp [spherical233T,spherical233H,spherical233F]
  constructor <;> ring
/-- The denominator factor and the factor over one have no common zero. -/
theorem spherical233_coprime (z : ℂ) : spherical233H z ≠ 0 ∨ spherical233F z ≠ 0 := by
  by_cases hz : z^3 = 1
  · left
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      norm_num at hz
    change z*(z^3+8) ≠ 0
    rw [hz]
    exact mul_ne_zero hz0 (by norm_num)
  · right
    change z^3-1 ≠ 0
    exact sub_ne_zero.mpr hz

/-- The sphere-valued quotient, with value one at infinity. -/
def spherical233Map : RiemannSphere → RiemannSphere :=
  sphereFractionMap (fun z ↦ (spherical233T z)^2) (fun z ↦ (spherical233H z)^3)

/-- The finite expression away from poles. -/
theorem spherical233Map_finite (z : ℂ) (hz : spherical233H z ≠ 0) :
    spherical233Map ↑z = ↑((spherical233T z)^2/(spherical233H z)^3 : ℂ) := by
  unfold spherical233Map
  rw [sphereFractionMap_coe]
  exact sphereFraction_finite _ _ (show (fun w : ℂ ↦ (spherical233H w)^3) z ≠ 0 from pow_ne_zero _ hz)

/-- The point zero is mapped to infinity. -/
theorem spherical233Map_zero : spherical233Map ↑(0 : ℂ) = infinity := by
  unfold spherical233Map
  rw [sphereFractionMap_coe, sphereFraction_infinity]
  simp [spherical233H]

/-- The point at infinity is mapped to one. -/
theorem spherical233Map_infinity : spherical233Map infinity = ↑(1 : ℂ) := by
  unfold spherical233Map
  exact sphereFractionMap_infinity _ _

open scoped Classical in
/-- The three-value local multiplicity formula at every finite point. -/
theorem spherical233_localMultiplicity_finite (a : ℂ) :
    localMultiplicity spherical233Map ↑a =
      if spherical233Map ↑a = ↑(0 : ℂ) then 2
      else if spherical233Map ↑a = infinity then 3
      else if spherical233Map ↑a = ↑(1 : ℂ) then 3 else 1 := by
  have ht : AnalyticAt ℂ spherical233T a := by change AnalyticAt ℂ (fun z : ℂ ↦ (z^3)^2-20*z^3-8) a; fun_prop
  have hh : AnalyticAt ℂ spherical233H a := by change AnalyticAt ℂ (fun z : ℂ ↦ z*(z^3+8)) a; fun_prop
  have hf : AnalyticAt ℂ spherical233F a := by change AnalyticAt ℂ (fun z : ℂ ↦ z^3-1) a; fun_prop
  have hd := spherical233_derivatives a
  have hh1 := sphereFractionMap_spherical_localMultiplicity spherical233T spherical233H spherical233F a 3 64
    (by decide) (by norm_num) ht hh hf (spherical233_coprime a)
    (Filter.Eventually.of_forall spherical233_identity) (by simpa using hd.1) (by simpa using hd.2)
  exact hh1
private def spherical233ReverseH (w : ℂ) : ℂ := 1+8*w^3

private theorem spherical233H_inv (w : ℂ) (hw : w ≠ 0) :
    spherical233H w⁻¹ = spherical233ReverseH w / w^4 := by
  rw [spherical233H_apply]
  dsimp [spherical233ReverseH]
  simp only [inv_pow]
  field_simp

private def spherical233ReverseF (w : ℂ) : ℂ := 1-w^3

private theorem spherical233F_inv (w : ℂ) (hw : w ≠ 0) :
    spherical233F w⁻¹ = spherical233ReverseF w / w^3 := by
  rw [spherical233F_apply]
  dsimp [spherical233ReverseF]
  simp only [inv_pow]
  field_simp

private theorem spherical233_infinity_result :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical233Map ∧ localMultiplicity spherical233Map infinity = 3 := by
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical233T := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ (z^3)^2-20*z^3-8)
    exact (((contMDiff_id.pow 3).pow 2).sub (contMDiff_const.mul (contMDiff_id.pow 3))).sub contMDiff_const
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical233H := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ z*(z^3+8))
    exact contMDiff_id.mul ((contMDiff_id.pow 3).add contMDiff_const)
  have hcop : ∀ z, spherical233T z ^ 2 ≠ 0 ∨ spherical233H z ^ 3 ≠ 0 := by
    intro z
    by_cases hz : spherical233H z = 0
    · left
      have hs := spherical_factors_pairwise_ne (spherical233T z) (spherical233H z)
        (spherical233F z) 64 3 (by decide) (by norm_num) (spherical233_coprime z) (spherical233_identity z)
      exact pow_ne_zero _ ((hs.1 hz).1)
    · exact Or.inr (pow_ne_zero _ hz)
  have hH : AnalyticAt ℂ spherical233ReverseH 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1+8*w^3) 0
    fun_prop
  have hF : AnalyticAt ℂ spherical233ReverseF 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1-w^3) 0
    fun_prop
  obtain ⟨u,hu,hu0,he⟩ := sphereFractionMap_infinity_factor_of_identity
    spherical233T spherical233H spherical233F spherical233ReverseH spherical233ReverseF
    3 4 3 64 (by decide) (by norm_num) (by decide) spherical233_identity
    spherical233H_inv spherical233F_inv hH (by simp [spherical233ReverseH]) hF (by simp [spherical233ReverseF])
  exact sphereFractionMap_infinity_of_factor spherical233T spherical233H 3 u ht hh hcop hu hu0 he

/-- The local multiplicity at infinity is three. -/
theorem spherical233Map_localMultiplicity_infinity :
    localMultiplicity spherical233Map infinity = 3 := spherical233_infinity_result.2

/-- The spherical map is holomorphic at every point, including infinity. -/
theorem contMDiff_spherical233Map : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical233Map := spherical233_infinity_result.1

/-- The map takes different values at zero and infinity. -/
theorem spherical233Map_nonconstant : ∃ x y, spherical233Map x ≠ spherical233Map y := by
  refine ⟨↑(0 : ℂ),infinity,?_⟩
  rw [spherical233Map_zero,spherical233Map_infinity]
  exact OnePoint.infty_ne_coe 1

/-- The spherical map is surjective. -/
theorem spherical233Map_surjective : Surjective spherical233Map := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical233Map.mdifferentiable (by simp)) spherical233Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical233Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.surjective

/-- Every fiber of the spherical map is finite. -/
theorem spherical233Map_finite_fiber (y : RiemannSphere) : (spherical233Map ⁻¹' {y}).Finite := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical233Map.mdifferentiable (by simp)) spherical233Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical233Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.finite_fiber y

open scoped Classical in
/-- The local multiplicity is determined by the image in the three values. -/
theorem spherical233_localMultiplicity_all (x : RiemannSphere) :
    localMultiplicity spherical233Map x =
      if spherical233Map x = ↑(0 : ℂ) then 2
      else if spherical233Map x = infinity then 3
      else if spherical233Map x = ↑(1 : ℂ) then 3 else 1 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [spherical233Map_infinity,spherical233Map_localMultiplicity_infinity]
    simp
  | coe a => exact spherical233_localMultiplicity_finite a
end ComplexGeometry
