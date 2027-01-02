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

/-! # The spherical map of type (2,3,4) -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- The numerator factor of the spherical map. -/
def spherical234T (z : ℂ) : ℂ := (z^4)^3 - 33*(z^4)^2 - 33*z^4 + 1

/-- The denominator factor of the spherical map. -/
def spherical234H (z : ℂ) : ℂ := (z^4)^2+14*z^4+1

/-- The factor controlling the fiber over one. -/
def spherical234F (z : ℂ) : ℂ := z*(z^4-1)

/-- The explicit numerator factor. -/
theorem spherical234T_apply (z : ℂ) : spherical234T z = (z^4)^3 - 33*(z^4)^2 - 33*z^4 + 1 := by rfl

/-- The explicit denominator factor. -/
theorem spherical234H_apply (z : ℂ) : spherical234H z = (z^4)^2+14*z^4+1 := by rfl

/-- The explicit factor over one. -/
theorem spherical234F_apply (z : ℂ) : spherical234F z = z*(z^4-1) := by rfl

/-- The polynomial identity relating the three factors. -/
theorem spherical234_identity (z : ℂ) :
    (spherical234H z)^3 - (spherical234T z)^2 = 108 * (spherical234F z)^4 := by
  dsimp [spherical234T,spherical234H,spherical234F]
  ring

/-- The derivative identities used to compute the local multiplicities. -/
theorem spherical234_derivatives (z : ℂ) :
    3*deriv spherical234H z*spherical234F z - 4*spherical234H z*deriv spherical234F z = 4*spherical234T z ∧
    2*deriv spherical234T z*spherical234H z - 3*spherical234T z*deriv spherical234H z = 4*108*(spherical234F z)^3 := by
  have ht : deriv spherical234T z = 12*z^11-264*z^7-132*z^3 := by
    change deriv (fun w : ℂ ↦ (w^4)^3-33*(w^4)^2-33*w^4+1) z = _
    simp (disch := fun_prop) [deriv_fun_sub,deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
    ring
  have hh : deriv spherical234H z = 8*z^7+56*z^3 := by
    change deriv (fun w : ℂ ↦ (w^4)^2+14*w^4+1) z = _
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
    ring
  have hf : deriv spherical234F z = 5*z^4-1 := by
    change deriv (fun w : ℂ ↦ w*(w^4-1)) z = _
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_sub,deriv_fun_pow]
    ring
  rw [ht,hh,hf]
  dsimp [spherical234T,spherical234H,spherical234F]
  constructor <;> ring

/-- The denominator factor and the factor over one have no common zero. -/
theorem spherical234_coprime (z : ℂ) : spherical234H z ≠ 0 ∨ spherical234F z ≠ 0 := by
  by_cases hz : z = 0
  · subst z
    left
    simp [spherical234H]
  by_cases hp : z^4 = 1
  · left
    change (z^4)^2+14*z^4+1 ≠ 0
    rw [hp]
    norm_num
  · right
    change z*(z^4-1) ≠ 0
    exact mul_ne_zero hz (sub_ne_zero.mpr hp)

/-- The sphere-valued quotient, with value one at infinity. -/
def spherical234Map : RiemannSphere → RiemannSphere :=
  sphereFractionMap (fun z ↦ (spherical234T z)^2) (fun z ↦ (spherical234H z)^3)

/-- The finite expression away from poles. -/
theorem spherical234Map_finite (z : ℂ) (hz : spherical234H z ≠ 0) :
    spherical234Map ↑z = ↑((spherical234T z)^2/(spherical234H z)^3 : ℂ) := by
  unfold spherical234Map
  rw [sphereFractionMap_coe]
  exact sphereFraction_finite _ _ (show (fun w : ℂ ↦ (spherical234H w)^3) z ≠ 0 from pow_ne_zero _ hz)

/-- The point zero is mapped to one. -/
theorem spherical234Map_zero : spherical234Map ↑(0 : ℂ) = ↑(1 : ℂ) := by
  rw [spherical234Map_finite 0 (by simp [spherical234H])]
  simp [spherical234T,spherical234H]

/-- The point at infinity is mapped to one. -/
theorem spherical234Map_infinity : spherical234Map infinity = ↑(1 : ℂ) := by
  unfold spherical234Map
  exact sphereFractionMap_infinity _ _

open scoped Classical in
/-- The three-value local multiplicity formula at every finite point. -/
theorem spherical234_localMultiplicity_finite (a : ℂ) :
    localMultiplicity spherical234Map ↑a =
      if spherical234Map ↑a = ↑(0 : ℂ) then 2
      else if spherical234Map ↑a = infinity then 3
      else if spherical234Map ↑a = ↑(1 : ℂ) then 4 else 1 := by
  have ht : AnalyticAt ℂ spherical234T a := by change AnalyticAt ℂ (fun z : ℂ ↦ (z^4)^3-33*(z^4)^2-33*z^4+1) a; fun_prop
  have hh : AnalyticAt ℂ spherical234H a := by change AnalyticAt ℂ (fun z : ℂ ↦ (z^4)^2+14*z^4+1) a; fun_prop
  have hf : AnalyticAt ℂ spherical234F a := by change AnalyticAt ℂ (fun z : ℂ ↦ z*(z^4-1)) a; fun_prop
  have hd := spherical234_derivatives a
  have hh1 := sphereFractionMap_spherical_localMultiplicity spherical234T spherical234H spherical234F a 4 108
    (by decide) (by norm_num) ht hh hf (spherical234_coprime a)
    (Filter.Eventually.of_forall spherical234_identity) (by simpa using hd.1) (by simpa using hd.2)
  exact hh1
private def spherical234ReverseH (w : ℂ) : ℂ := 1+14*w^4+w^8

private theorem spherical234H_inv (w : ℂ) (hw : w ≠ 0) :
    spherical234H w⁻¹ = spherical234ReverseH w / w^8 := by
  rw [spherical234H_apply]
  dsimp [spherical234ReverseH]
  simp only [inv_pow]
  field_simp

private def spherical234ReverseF (w : ℂ) : ℂ := 1-w^4

private theorem spherical234F_inv (w : ℂ) (hw : w ≠ 0) :
    spherical234F w⁻¹ = spherical234ReverseF w / w^5 := by
  rw [spherical234F_apply]
  dsimp [spherical234ReverseF]
  simp only [inv_pow]
  field_simp

private theorem spherical234_infinity_result :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical234Map ∧ localMultiplicity spherical234Map infinity = 4 := by
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical234T := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ (z^4)^3-33*(z^4)^2-33*z^4+1)
    exact ((((contMDiff_id.pow 4).pow 3).sub (contMDiff_const.mul ((contMDiff_id.pow 4).pow 2))).sub
      (contMDiff_const.mul (contMDiff_id.pow 4))).add contMDiff_const
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical234H := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ (z^4)^2+14*z^4+1)
    exact (((contMDiff_id.pow 4).pow 2).add (contMDiff_const.mul (contMDiff_id.pow 4))).add contMDiff_const
  have hcop : ∀ z, spherical234T z ^ 2 ≠ 0 ∨ spherical234H z ^ 3 ≠ 0 := by
    intro z
    by_cases hz : spherical234H z = 0
    · left
      have hs := spherical_factors_pairwise_ne (spherical234T z) (spherical234H z)
        (spherical234F z) 108 4 (by decide) (by norm_num) (spherical234_coprime z) (spherical234_identity z)
      exact pow_ne_zero _ ((hs.1 hz).1)
    · exact Or.inr (pow_ne_zero _ hz)
  have hH : AnalyticAt ℂ spherical234ReverseH 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1+14*w^4+w^8) 0
    fun_prop
  have hF : AnalyticAt ℂ spherical234ReverseF 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1-w^4) 0
    fun_prop
  obtain ⟨u,hu,hu0,he⟩ := sphereFractionMap_infinity_factor_of_identity
    spherical234T spherical234H spherical234F spherical234ReverseH spherical234ReverseF
    4 8 5 108 (by decide) (by norm_num) (by decide) spherical234_identity
    spherical234H_inv spherical234F_inv hH (by simp [spherical234ReverseH]) hF (by simp [spherical234ReverseF])
  exact sphereFractionMap_infinity_of_factor spherical234T spherical234H 4 u ht hh hcop hu hu0 he

/-- The local multiplicity at infinity is four. -/
theorem spherical234Map_localMultiplicity_infinity :
    localMultiplicity spherical234Map infinity = 4 := spherical234_infinity_result.2

/-- The spherical map is holomorphic at every point, including infinity. -/
theorem contMDiff_spherical234Map : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical234Map := spherical234_infinity_result.1

/-- The map takes different values. -/
theorem spherical234Map_nonconstant : ∃ x y, spherical234Map x ≠ spherical234Map y := by
  refine ⟨↑(2 : ℂ),↑(0 : ℂ),?_⟩
  rw [spherical234Map_zero]
  have hh : spherical234H 2 ≠ 0 := by rw [spherical234H_apply]; norm_num
  rw [spherical234Map_finite 2 hh]
  intro heq
  have heq' := OnePoint.coe_injective heq
  norm_num [spherical234T_apply,spherical234H_apply] at heq'

/-- The spherical map is surjective. -/
theorem spherical234Map_surjective : Surjective spherical234Map := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical234Map.mdifferentiable (by simp)) spherical234Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical234Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.surjective

/-- Every fiber of the spherical map is finite. -/
theorem spherical234Map_finite_fiber (y : RiemannSphere) : (spherical234Map ⁻¹' {y}).Finite := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical234Map.mdifferentiable (by simp)) spherical234Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical234Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.finite_fiber y

open scoped Classical in
/-- The local multiplicity is determined by the image in the three values. -/
theorem spherical234_localMultiplicity_all (x : RiemannSphere) :
    localMultiplicity spherical234Map x =
      if spherical234Map x = ↑(0 : ℂ) then 2
      else if spherical234Map x = infinity then 3
      else if spherical234Map x = ↑(1 : ℂ) then 4 else 1 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [spherical234Map_infinity,spherical234Map_localMultiplicity_infinity]
    simp
  | coe a => exact spherical234_localMultiplicity_finite a
end ComplexGeometry
