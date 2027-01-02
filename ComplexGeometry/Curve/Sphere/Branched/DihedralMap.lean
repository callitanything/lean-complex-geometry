module
import ComplexGeometry.Curve.Sphere.Branched.SphereFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # A dihedral rational map of the Riemann sphere -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

/-- The dihedral quotient with poles at the roots of unity. -/
def dihedralSphereMap (n : ℕ) : RiemannSphere → RiemannSphere :=
  sphereFractionMap (fun z ↦ (z^n + 1)^2) (fun z ↦ (z^n - 1)^2)

/-- At finite points away from the poles, the map is the displayed quotient. -/
theorem dihedralSphereMap_finite (n : ℕ) (z : ℂ) (hz : z^n - 1 ≠ 0) :
    dihedralSphereMap n ↑z = (((((z^n+1)^2)/((z^n-1)^2) : ℂ) : RiemannSphere)) := by
  unfold dihedralSphereMap
  rw [sphereFractionMap_coe]
  exact sphereFraction_finite _ _ (pow_ne_zero _ hz)

/-- Every root of unity of order dividing n is sent to infinity. -/
theorem dihedralSphereMap_pole (n : ℕ) (z : ℂ) (hz : z^n = 1) :
    dihedralSphereMap n ↑z = infinity := by
  unfold dihedralSphereMap
  rw [sphereFractionMap_coe]
  apply sphereFraction_infinity
  simp [hz]

/-- The source infinity is sent to one. -/
theorem dihedralSphereMap_infinity (n : ℕ) : dihedralSphereMap n infinity = ↑(1 : ℂ) := by
  unfold dihedralSphereMap
  exact sphereFractionMap_infinity _ _

/-- In the infinity chart, the dihedral quotient has a regular finite expression. -/
theorem dihedralSphereMap_infinity_expression (n : ℕ) (hn : 0 < n) :
    ∀ᶠ (w : ℂ) in 𝓝 (0 : ℂ),
      dihedralSphereMap n (reciprocal ↑w) = (((((1+w^n)^2)/((1-w^n)^2) : ℂ) : RiemannSphere)) := by
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), 1-w^n ≠ 0 := by
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ 1-w^n) 0 := contMDiffAt_const.sub (contMDiffAt_id.pow n)
    exact hs.continuousAt.eventually_ne (by simp [hn.ne'])
  filter_upwards [he] with w hw
  by_cases hw0 : w = 0
  · subst w
    simp [dihedralSphereMap, sphereFractionMap_infinity, reciprocal_zero, hn.ne']
  · have hwp : w^n ≠ 0 := pow_ne_zero _ hw0
    have ha : (w⁻¹)^n + 1 = (1+w^n)/w^n := by rw [inv_pow]; field_simp
    have hb : (w⁻¹)^n - 1 = (1-w^n)/w^n := by rw [inv_pow]; field_simp
    have hd : ((w⁻¹)^n-1)^2 ≠ 0 := by rw [hb]; exact pow_ne_zero _ (div_ne_zero hw hwp)
    rw [reciprocal_coe hw0]
    unfold dihedralSphereMap
    rw [sphereFractionMap_coe]
    rw [sphereFraction_finite (fun z : ℂ ↦ (z^n + 1)^2) (fun z : ℂ ↦ (z^n - 1)^2) hd]
    apply congrArg (fun z : ℂ ↦ (↑z : RiemannSphere))
    rw [ha,hb]
    field_simp

/-- Near zero, inversion leaves the dihedral quotient unchanged. -/
theorem dihedralSphereMap_reciprocal_eventually (n : ℕ) (hn : 0 < n) :
    ∀ᶠ (w : ℂ) in 𝓝 (0 : ℂ), dihedralSphereMap n (reciprocal ↑w) = dihedralSphereMap n ↑w := by
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), 1-w^n ≠ 0 := by
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ 1-w^n) 0 := contMDiffAt_const.sub (contMDiffAt_id.pow n)
    exact hs.continuousAt.eventually_ne (by simp [hn.ne'])
  filter_upwards [dihedralSphereMap_infinity_expression n hn,he] with w hw hden
  rw [hw]
  have hd : (w^n-1)^2 ≠ 0 := by
    apply pow_ne_zero
    intro hz
    apply hden
    have hh : w^n = 1 := sub_eq_zero.mp hz
    rw [hh,sub_self]
  unfold dihedralSphereMap
  rw [sphereFractionMap_coe]
  rw [sphereFraction_finite (fun z : ℂ ↦ (z^n + 1)^2) (fun z : ℂ ↦ (z^n - 1)^2) hd]
  apply congrArg (fun z : ℂ ↦ (↑z : RiemannSphere))
  have hsq : (w^n-1)^2 = (1-w^n)^2 := by ring
  rw [hsq,add_comm]

/-- The dihedral quotient is holomorphic on the whole sphere. -/
theorem contMDiff_dihedralSphereMap (n : ℕ) (hn : 0 < n) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (dihedralSphereMap n) := by
  unfold dihedralSphereMap
  apply contMDiff_sphereFractionMap
  · exact ((contMDiff_id.pow n).add contMDiff_const).pow 2
  · exact ((contMDiff_id.pow n).sub contMDiff_const).pow 2
  · intro z
    by_cases hp : z^n + 1 = 0
    · right
      apply pow_ne_zero
      intro hm
      have hz : z^n = 1 := sub_eq_zero.mp hm
      rw [hz] at hp
      norm_num at hp
    · exact Or.inl (pow_ne_zero _ hp)
  · let h : ℂ → RiemannSphere := fun w ↦ ((((1+w^n)^2)/((1-w^n)^2) : ℂ) : RiemannSphere)
    have hnum : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ (1+w^n)^2) 0 := ((contMDiffAt_const.add (contMDiffAt_id.pow n)).pow 2)
    have hden : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ (1-w^n)^2) 0 := ((contMDiffAt_const.sub (contMDiffAt_id.pow n)).pow 2)
    have hden0 : (1-(0 : ℂ)^n)^2 ≠ 0 := by simp [hn.ne']
    have hhi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ affine.symm (((1+(0 : ℂ)^n)^2)/((1-(0 : ℂ)^n)^2)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑(0 : ℂ) : RiemannSphere)) (mem_univ _)
    refine ⟨h, ?_, ?_⟩
    · change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affine.symm ∘ (fun w : ℂ ↦ ((1+w^n)^2)/((1-w^n)^2))) 0
      exact hhi.comp 0 (hnum.div₀ hden hden0)
    simpa only [dihedralSphereMap, h] using dihedralSphereMap_infinity_expression n hn
end ComplexGeometry
