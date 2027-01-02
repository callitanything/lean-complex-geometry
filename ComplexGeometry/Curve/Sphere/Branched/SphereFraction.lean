module
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Sphere-valued quotients and the chart at infinity -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

/-- A quotient of scalar functions, taking the value at infinity at denominator zeros. -/
def sphereFraction (f g : ℂ → ℂ) (z : ℂ) : RiemannSphere :=
  if g z = 0 then infinity else ↑(f z / g z)

/-- The finite expression at a point where the denominator is nonzero. -/
theorem sphereFraction_finite (f g : ℂ → ℂ) {z : ℂ} (hg : g z ≠ 0) :
    sphereFraction f g z = ↑(f z / g z) := by
  unfold sphereFraction
  exact ite_eq_right hg

/-- A denominator zero is sent to infinity. -/
theorem sphereFraction_infinity (f g : ℂ → ℂ) {z : ℂ} (hg : g z = 0) :
    sphereFraction f g z = infinity := by
  unfold sphereFraction
  exact ite_eq_left hg

/-- Away from the numerator zeros, a sphere quotient has the reciprocal expression. -/
theorem sphereFraction_reciprocal (f g : ℂ → ℂ) {z : ℂ} (hf : f z ≠ 0) :
    sphereFraction f g z = reciprocal ↑(g z / f z) := by
  by_cases hg : g z = 0
  · simp [sphereFraction, hg, reciprocal_zero]
  · rw [sphereFraction, ite_eq_right hg, reciprocal_coe (div_ne_zero hg hf), inv_div]

/-- A quotient with no common zero is holomorphic at every finite point. -/
theorem contMDiff_sphereFraction (f g : ℂ → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (hn : ∀ z, f z ≠ 0 ∨ g z ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (sphereFraction f g) := by
  intro z
  by_cases hgz : g z = 0
  · have hfz : f z ≠ 0 := (hn z).resolve_right (not_not.mpr hgz)
    have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ atInfinity.symm (g z / f z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas infinity)
        (by rw [atInfinity_target]; trivial)
    apply (hi.comp z ((hg z).div₀ (hf z) hfz)).congr_of_eventuallyEq
    filter_upwards [(hf z).continuousAt.eventually_ne hfz] with y hy
    exact sphereFraction_reciprocal f g hy
  · have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ affine.symm (f z / g z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑(0 : ℂ) : RiemannSphere))
        (mem_univ _)
    apply (hi.comp z ((hf z).div₀ (hg z) hgz)).congr_of_eventuallyEq
    filter_upwards [(hg z).continuousAt.eventually_ne hgz] with y hy
    simp [sphereFraction, hy]

/-- Extend the affine quotient by the value one at the source infinity. -/
def sphereFractionMap (f g : ℂ → ℂ) (z : RiemannSphere) : RiemannSphere :=
  z.elim (↑(1 : ℂ)) (sphereFraction f g)

/-- The extended map agrees with the quotient at finite points. -/
theorem sphereFractionMap_coe (f g : ℂ → ℂ) (z : ℂ) :
    sphereFractionMap f g ↑z = sphereFraction f g z := by
  unfold sphereFractionMap
  rfl

/-- The source infinity is sent to one. -/
theorem sphereFractionMap_infinity (f g : ℂ → ℂ) :
    sphereFractionMap f g infinity = ↑(1 : ℂ) := by
  unfold sphereFractionMap
  rfl

/-- An affine quotient with a holomorphic extension in the infinity chart is holomorphic. -/
theorem contMDiff_sphereFractionMap (f g : ℂ → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (hn : ∀ z, f z ≠ 0 ∨ g z ≠ 0)
    (hinf : ∃ h : ℂ → RiemannSphere, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h 0 ∧
      ∀ᶠ (w : ℂ) in 𝓝 (0 : ℂ), sphereFractionMap f g (reciprocal ↑w) = h w) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (sphereFractionMap f g) := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    obtain ⟨h,hh,he⟩ := hinf
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ atInfinity infinity := by
      simpa only [chartAt_infinity] using
        (isLocalDiffeomorphAt_chartAt (mem_chart_source ℂ infinity)).contMDiffAt
    apply (hh.comp infinity (by simpa only [atInfinity_infinity] using hc)).congr_of_eventuallyEq
    have hev : ∀ᶠ y in 𝓝 infinity, sphereFractionMap f g (reciprocal ↑(atInfinity y)) = h (atInfinity y) := by
      have ht : Tendsto atInfinity (𝓝 infinity) (𝓝 (0 : ℂ)) := by
        simpa only [atInfinity_infinity] using hc.continuousAt.tendsto
      exact ht.eventually he
    filter_upwards [hev,atInfinity.open_source.mem_nhds (mem_chart_source ℂ infinity)] with y hy hy'
    simpa only [Function.comp_apply, ← atInfinity_symm, atInfinity.left_inv hy'] using hy
  | coe z =>
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ affine (↑z : RiemannSphere) := by
      simpa only [chartAt_coe] using
        (isLocalDiffeomorphAt_chartAt (mem_chart_source ℂ (↑z : RiemannSphere))).contMDiffAt
    have hfrac := contMDiff_sphereFraction f g hf hg hn
    apply ((hfrac z).comp (↑z : RiemannSphere) (by simpa only [affine_coe] using hc)).congr_of_eventuallyEq
    filter_upwards [affine.open_source.mem_nhds (mem_chart_source ℂ (↑z : RiemannSphere))] with y hy
    have he := affine.left_inv hy
    change sphereFractionMap f g y = sphereFraction f g (affine y)
    rw [← he]
    rfl
end ComplexGeometry
