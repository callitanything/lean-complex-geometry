module

public import ComplexGeometry.LineBundle.Curvature.Nonvanishing
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Surface.Blowup.Numerical.LiftDegrees
public import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# Detecting independent classes by restriction to curves
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open InnerProductSpace

variable [T2Space M]
variable {ι κ : Type} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (a : Weight L) (b : Weight K)

open RiemannSphere PointBlowup LineCocycle
open scoped RiemannSphere

theorem single_flat {s t : ℝ} {u : M → ℝ} (hu : ContMDiff R 𝓘(ℝ) ∞ u)
    (he : s • a.form.val + t • b.form.val + (2 : ℝ) • ddbarForm E u = 0)
    {φ : RiemannSphere → M} (hφ : ContMDiff J C ∞ φ)
    (hl : L.degreeOnCurve hφ = 1) (hk : K.degreeOnCurve hφ = 0) :
    s = 0 := by
  change (L.pullback hφ).degree = 1 at hl
  have hn := RiemannSphere.finrank_eq_degree_add_one (L.pullback hφ)
  rw [hl] at hn
  have : Nontrivial (L.pullback hφ).sections := by
    by_contra! hn'
    rw [Module.finrank_eq_zero_of_subsingleton] at hn
    norm_num at hn
  obtain ⟨p,hp⟩ := exists_ne (0 : (L.pullback hφ).sections)
  by_contra hs
  have hz := (RiemannSphere.isTrivial_iff_degree_eq_zero _).mp
    (show (L.pullback hφ).IsTrivial from
      ⟨p, no_zero_section a b hu he hφ hs
        ((RiemannSphere.isTrivial_iff_degree_eq_zero _).mpr hk) p hp⟩)
  rw [hl] at hz
  exact one_ne_zero hz

theorem independent
    {φ ψ : RiemannSphere → M} (hφ : ContMDiff J C ∞ φ) (hψ : ContMDiff J C ∞ ψ)
    (h1 : L.degreeOnCurve hφ = 1) (h2 : K.degreeOnCurve hφ = 0)
    (h3 : K.degreeOnCurve hψ = 1) (h4 : L.degreeOnCurve hψ = 0) :
    ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → ∀ u : M → ℝ, ContMDiff R 𝓘(ℝ) ∞ u →
      s • a.form.val + t • b.form.val + (2 : ℝ) • ddbarForm E u ≠ 0 := by
  rintro s t (hs|ht) u hu he
  · exact hs (single_flat a b hu he hφ h1 h2)
  · rw [add_comm (s • _)] at he
    exact ht (single_flat b a hu he hψ h3 h4)
end ComplexGeometry.SurfaceAnalysis.Curvature
