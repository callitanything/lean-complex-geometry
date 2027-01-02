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

/-! # The spherical map of type (2,3,5) -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- The numerator factor of the spherical map. -/
def spherical235T (z : ℂ) : ℂ := (z^5)^6+522*((z^5)^5-z^5)-10005*((z^5)^4+(z^5)^2)+1

/-- The denominator factor of the spherical map. -/
def spherical235H (z : ℂ) : ℂ := (z^5)^4-228*((z^5)^3-z^5)+494*(z^5)^2+1

/-- The factor controlling the fiber over one. -/
def spherical235F (z : ℂ) : ℂ := z*((z^5)^2+11*z^5-1)

/-- The explicit numerator factor. -/
theorem spherical235T_apply (z : ℂ) : spherical235T z = (z^5)^6+522*((z^5)^5-z^5)-10005*((z^5)^4+(z^5)^2)+1 := by rfl

/-- The explicit denominator factor. -/
theorem spherical235H_apply (z : ℂ) : spherical235H z = (z^5)^4-228*((z^5)^3-z^5)+494*(z^5)^2+1 := by rfl

/-- The explicit factor over one. -/
theorem spherical235F_apply (z : ℂ) : spherical235F z = z*((z^5)^2+11*z^5-1) := by rfl

/-- The polynomial identity relating the three factors. -/
theorem spherical235_identity (z : ℂ) :
    (spherical235H z)^3 - (spherical235T z)^2 = -1728 * (spherical235F z)^5 := by
  dsimp [spherical235T,spherical235H,spherical235F]
  ring

/-- The derivative identities used to compute the local multiplicities. -/
theorem spherical235_derivatives (z : ℂ) :
    3*deriv spherical235H z*spherical235F z - 5*spherical235H z*deriv spherical235F z = 5*spherical235T z ∧
    2*deriv spherical235T z*spherical235H z - 3*spherical235T z*deriv spherical235H z = 5*(-1728)*(spherical235F z)^4 := by
  have ht : deriv spherical235T z =
      (6*(z^5)^5+2610*(z^5)^4-40020*(z^5)^3-20010*z^5-522)*5*z^4 := by
    change deriv (fun w : ℂ ↦ (w^5)^6+522*((w^5)^5-w^5)-10005*((w^5)^4+(w^5)^2)+1) z = _
    simp (disch := fun_prop) [deriv_fun_sub,deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
    ring
  have hh : deriv spherical235H z =
      (4*(z^5)^3-684*(z^5)^2+988*z^5+228)*5*z^4 := by
    change deriv (fun w : ℂ ↦ (w^5)^4-228*((w^5)^3-w^5)+494*(w^5)^2+1) z = _
    simp (disch := fun_prop) [deriv_fun_sub,deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
    ring
  have hf : deriv spherical235F z = 11*(z^5)^2+66*z^5-1 := by
    change deriv (fun w : ℂ ↦ w*((w^5)^2+11*w^5-1)) z = _
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_sub,deriv_fun_add,deriv_fun_pow]
    ring
  rw [ht,hh,hf]
  dsimp [spherical235T,spherical235H,spherical235F]
  constructor <;> ring

/-- The denominator factor and the factor over one have no common zero. -/
theorem spherical235_coprime (z : ℂ) : spherical235H z ≠ 0 ∨ spherical235F z ≠ 0 := by
  by_cases hz : z = 0
  · subst z
    left
    simp [spherical235H]
  by_cases hp : (z^5)^2+11*z^5-1 = 0
  · left
    have hi : spherical235H z = ((z^5)^2-239*z^5-1)*((z^5)^2+11*z^5-1)+3125*(z^5)^2 := by
      change (z^5)^4-228*((z^5)^3-z^5)+494*(z^5)^2+1 = _
      ring
    rw [hi,hp,mul_zero,zero_add]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ hz))
  · right
    change z*((z^5)^2+11*z^5-1) ≠ 0
    exact mul_ne_zero hz hp

/-- The sphere-valued quotient, with value one at infinity. -/
def spherical235Map : RiemannSphere → RiemannSphere :=
  sphereFractionMap (fun z ↦ (spherical235T z)^2) (fun z ↦ (spherical235H z)^3)

/-- The finite expression away from poles. -/
theorem spherical235Map_finite (z : ℂ) (hz : spherical235H z ≠ 0) :
    spherical235Map ↑z = ↑((spherical235T z)^2/(spherical235H z)^3 : ℂ) := by
  unfold spherical235Map
  rw [sphereFractionMap_coe]
  exact sphereFraction_finite _ _ (show (fun w : ℂ ↦ (spherical235H w)^3) z ≠ 0 from pow_ne_zero _ hz)

/-- The point zero is mapped to one. -/
theorem spherical235Map_zero : spherical235Map ↑(0 : ℂ) = ↑(1 : ℂ) := by
  rw [spherical235Map_finite 0 (by simp [spherical235H])]
  simp [spherical235T,spherical235H]

/-- The point at infinity is mapped to one. -/
theorem spherical235Map_infinity : spherical235Map infinity = ↑(1 : ℂ) := by
  unfold spherical235Map
  exact sphereFractionMap_infinity _ _

open scoped Classical in
/-- The three-value local multiplicity formula at every finite point. -/
theorem spherical235_localMultiplicity_finite (a : ℂ) :
    localMultiplicity spherical235Map ↑a =
      if spherical235Map ↑a = ↑(0 : ℂ) then 2
      else if spherical235Map ↑a = infinity then 3
      else if spherical235Map ↑a = ↑(1 : ℂ) then 5 else 1 := by
  have ht : AnalyticAt ℂ spherical235T a := by change AnalyticAt ℂ (fun z : ℂ ↦ (z^5)^6+522*((z^5)^5-z^5)-10005*((z^5)^4+(z^5)^2)+1) a; fun_prop
  have hh : AnalyticAt ℂ spherical235H a := by change AnalyticAt ℂ (fun z : ℂ ↦ (z^5)^4-228*((z^5)^3-z^5)+494*(z^5)^2+1) a; fun_prop
  have hf : AnalyticAt ℂ spherical235F a := by change AnalyticAt ℂ (fun z : ℂ ↦ z*((z^5)^2+11*z^5-1)) a; fun_prop
  have hd := spherical235_derivatives a
  have hh1 := sphereFractionMap_spherical_localMultiplicity spherical235T spherical235H spherical235F a 5 (-1728)
    (by decide) (by norm_num) ht hh hf (spherical235_coprime a)
    (Filter.Eventually.of_forall spherical235_identity) (by simpa using hd.1) (by simpa using hd.2)
  exact hh1

private def spherical235ReverseH (w : ℂ) : ℂ := 1-228*w^5+494*w^10+228*w^15+w^20

private theorem spherical235H_inv (w : ℂ) (hw : w ≠ 0) :
    spherical235H w⁻¹ = spherical235ReverseH w / w^20 := by
  rw [spherical235H_apply]
  dsimp [spherical235ReverseH]
  simp only [inv_pow]
  field_simp
  ring

private def spherical235ReverseF (w : ℂ) : ℂ := 1+11*w^5-w^10

private theorem spherical235F_inv (w : ℂ) (hw : w ≠ 0) :
    spherical235F w⁻¹ = spherical235ReverseF w / w^11 := by
  rw [spherical235F_apply]
  dsimp [spherical235ReverseF]
  simp only [inv_pow]
  field_simp

private theorem spherical235_infinity_result :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical235Map ∧ localMultiplicity spherical235Map infinity = 5 := by
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical235T := by
    intro z
    have h : AnalyticAt ℂ spherical235T z := by
      change AnalyticAt ℂ (fun w : ℂ ↦ (w^5)^6+522*((w^5)^5-w^5)-10005*((w^5)^4+(w^5)^2)+1) z
      fun_prop
    exact h.contDiffAt.contMDiffAt
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical235H := by
    intro z
    have h : AnalyticAt ℂ spherical235H z := by
      change AnalyticAt ℂ (fun w : ℂ ↦ (w^5)^4-228*((w^5)^3-w^5)+494*(w^5)^2+1) z
      fun_prop
    exact h.contDiffAt.contMDiffAt
  have hcop : ∀ z, spherical235T z ^ 2 ≠ 0 ∨ spherical235H z ^ 3 ≠ 0 := by
    intro z
    by_cases hz : spherical235H z = 0
    · left
      have hs := spherical_factors_pairwise_ne (spherical235T z) (spherical235H z)
        (spherical235F z) (-1728) 5 (by decide) (by norm_num) (spherical235_coprime z) (spherical235_identity z)
      exact pow_ne_zero _ ((hs.1 hz).1)
    · exact Or.inr (pow_ne_zero _ hz)
  have hH : AnalyticAt ℂ spherical235ReverseH 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1-228*w^5+494*w^10+228*w^15+w^20) 0
    fun_prop
  have hF : AnalyticAt ℂ spherical235ReverseF 0 := by
    change AnalyticAt ℂ (fun w : ℂ ↦ 1+11*w^5-w^10) 0
    fun_prop
  obtain ⟨u,hu,hu0,he⟩ := sphereFractionMap_infinity_factor_of_identity
    spherical235T spherical235H spherical235F spherical235ReverseH spherical235ReverseF
    5 20 11 (-1728) (by decide) (by norm_num) (by decide) spherical235_identity
    spherical235H_inv spherical235F_inv hH (by simp [spherical235ReverseH]) hF (by simp [spherical235ReverseF])
  exact sphereFractionMap_infinity_of_factor spherical235T spherical235H 5 u ht hh hcop hu hu0 he

/-- The local multiplicity at infinity is five. -/
theorem spherical235Map_localMultiplicity_infinity :
    localMultiplicity spherical235Map infinity = 5 := spherical235_infinity_result.2

/-- The spherical map is holomorphic at every point, including infinity. -/
theorem contMDiff_spherical235Map : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ spherical235Map := spherical235_infinity_result.1

/-- The map takes different values. -/
theorem spherical235Map_nonconstant : ∃ x y, spherical235Map x ≠ spherical235Map y := by
  refine ⟨↑(1 : ℂ),↑(0 : ℂ),?_⟩
  rw [spherical235Map_zero]
  have hh : spherical235H 1 ≠ 0 := by rw [spherical235H_apply]; norm_num
  rw [spherical235Map_finite 1 hh]
  intro heq
  have heq' := OnePoint.coe_injective heq
  norm_num [spherical235T_apply,spherical235H_apply] at heq'

/-- The spherical map is surjective. -/
theorem spherical235Map_surjective : Surjective spherical235Map := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical235Map.mdifferentiable (by simp)) spherical235Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical235Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.surjective

/-- Every fiber of the spherical map is finite. -/
theorem spherical235Map_finite_fiber (y : RiemannSphere) : (spherical235Map ⁻¹' {y}).Finite := by
  let q := FiniteHolomorphicMap.ofMDifferentiable
    (contMDiff_spherical235Map.mdifferentiable (by simp)) spherical235Map_nonconstant
  have hq : (q : RiemannSphere → RiemannSphere) = spherical235Map := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  simpa only [hq] using q.finite_fiber y

open scoped Classical in
/-- The local multiplicity is determined by the image in the three values. -/
theorem spherical235_localMultiplicity_all (x : RiemannSphere) :
    localMultiplicity spherical235Map x =
      if spherical235Map x = ↑(0 : ℂ) then 2
      else if spherical235Map x = infinity then 3
      else if spherical235Map x = ↑(1 : ℂ) then 5 else 1 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [spherical235Map_infinity,spherical235Map_localMultiplicity_infinity]
    simp
  | coe a => exact spherical235_localMultiplicity_finite a
end ComplexGeometry
