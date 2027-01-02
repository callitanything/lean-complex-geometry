module

public import ComplexGeometry.Curve.Sphere.Residue.LogClass
public import ComplexGeometry.Curve.Residue.Trace.Disc
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Sphere.Transition
import ComplexGeometry.LineBundle.Section.Compact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import ComplexGeometry.Curve.Residue.Trace.Residue

/-!
# The logarithmic section on the Riemann sphere

In the standard coordinate the principal part of $dz/z$ at zero defines the logarithmic
class. In a general coordinate $w=e(z)$ its canonical coefficient on the punctured disc
is $e(1)_0^{-1}/z$. Every class in $H^1(\mathbb P^1,K)$ is its residue trace times
the logarithmic class.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Metric Opposite
open scoped ContDiff Manifold Topology Real
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality ComplexGeometry.ANNSComparison
open ComplexGeometry.ResidueTrace

namespace ComplexGeometry.RiemannSphere

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The charts of the sphere use the topology of `ℂ` as a normed field. A second path to
-- it, through C*-algebras, makes the comparison of terms on the sphere very slow.
attribute [-instance] CommCStarAlgebra.toNormedCommRing

variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

/-- The punctured disc of radius two. -/
abbrev puncturedDisc : Opens RiemannSphere := coordinateDisc origin 2 ⊓ pointComplement origin

/-- A point of the punctured disc is a nonzero finite point of norm less than two. -/
theorem mem_puncturedDisc {x : RiemannSphere} : x ∈ puncturedDisc ↔
    ∃ z : ℂ, x = ↑z ∧ ‖z‖ < 2 ∧ z ≠ 0 := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    induction x using OnePoint.rec with
    | infty => exact absurd h₁ (by simp [affine])
    | coe z =>
      refine ⟨z,rfl,?_,fun h ↦ h₃ (h ▸ rfl)⟩
      have h : z ∈ ball (0 : ℂ) 2 := h₂
      rwa [mem_ball_zero_iff] at h
  · rintro ⟨z,rfl,h,hz⟩
    refine ⟨⟨by simp [affine],?_⟩,fun h ↦ hz (OnePoint.coe_injective h)⟩
    change z ∈ ball (0 : ℂ) 2
    rwa [mem_ball_zero_iff]

/-- The form `dz/z` as a canonical section, read in the coordinate `w = e z`. -/
@[expose] def logSection : ((canonicalLine ℂ RiemannSphere).restrict puncturedDisc).sections :=
  ⟨fun x ↦ (e 1 0)⁻¹ * (affine x.val)⁻¹,by
    rw [LineCocycle.mem_sections_iff_at_index]
    intro x
    obtain ⟨z,hx,-,hz⟩ := mem_puncturedDisc.mp x.property
    have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affine : RiemannSphere → ℂ) x.val := by
      rw [hx]
      exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑z : RiemannSphere))
        (mem_chart_source ℂ (↑z : RiemannSphere))
    have hne : affine x.val ≠ 0 := by rw [hx]; exact hz
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y : puncturedDisc ↦ (e 1 0)⁻¹ * (affine y.val)⁻¹) x :=
      contMDiffAt_const.mul ((ha.comp x contMDiff_subtypeVal.contMDiffAt).inv₀ hne)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    obtain ⟨u,hy,-,-⟩ := mem_puncturedDisc.mp y.property
    change transition ℂ y.val x.val y.val * _ = _
    rw [hy,hx,transition_affine,one_mul]⟩

/-- The coordinate coefficient of the logarithmic section is the reciprocal coordinate. -/
theorem coeff_logSection (x : puncturedDisc) :
    ((canonicalLine ℂ RiemannSphere).restrict puncturedDisc).coeff (logSection e).val origin x =
      (e 1 0)⁻¹ * (affine x.val)⁻¹ := by
  obtain ⟨z,hx,-,-⟩ := mem_puncturedDisc.mp x.property
  change transition ℂ x.val origin x.val * _ = _
  rw [hx,transition_affine,one_mul]
  change (e 1 0)⁻¹ * (affine x.val)⁻¹ = _
  rw [hx]

/-- Every class of degree one of the canonical line is a multiple of the logarithmic class. -/
theorem eq_smul_sphereLogClass (ξ : (canonicalLine ℂ RiemannSphere).cohomology 1) :
    ξ = serreTrace RiemannSphere ξ • sphereLogClass := by
  let K := canonicalLine ℂ RiemannSphere
  have ht : (K.homLine K).IsTrivial := isTrivial_homLine_iff.mpr ⟨Iso.refl K⟩
  have hd : Module.finrank ℂ (K.cohomology 1) = 1 :=
    K.finrank_hom_canonicalLine.symm.trans ht.finrank_eq_one
  have hn : sphereLogClass ≠ 0 := fun h ↦ by
    have := serreTrace_sphereLogClass
    rw [h,map_zero] at this
    exact zero_ne_one this
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' sphereLogClass hn).mp hd ξ
  rw [map_smul,serreTrace_sphereLogClass,smul_eq_mul,mul_one]

end ComplexGeometry.RiemannSphere
