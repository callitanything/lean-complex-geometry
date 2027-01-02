module

public import ComplexGeometry.Manifold.Function.HolomorphicLog
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Potential
public import ComplexGeometry.Surface.Period.Pointwise.Positive

/-!
# A smooth branch of the logarithm of a holomorphic unit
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

variable {x : M}

open ANNS.LineClass

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem lift_holomorphic {g f : M → ℂ} (hc : ContinuousAt g x)
    (he : (fun y ↦ Complex.exp (g y)) =ᶠ[𝓝 x] f)
    (hf : ContMDiffAt C J ∞ f x) :
    ContMDiffAt C J ∞ g x := by
  have h : ContMDiffAt C J ∞ (fun y ↦ g y / period) x := by
    apply contMDiffAt_of_exp (hc.div_const period) _ hf
    filter_upwards [he] with y hy
    simpa [Exp,period_ne] using hy
  have h' : ContMDiffAt C J ∞ (fun y ↦ g y / period * period) x := h.mul contMDiffAt_const
  simpa only [div_mul_cancel₀ _ period_ne] using h'

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem branch {k : M → ℂ} (hk : ∀ᶠ y in 𝓝 x, ContMDiffAt R D ∞ k y) (hne : k x ≠ 0) :
    ∃ z : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt R D ∞ z y ∧ Complex.exp (z y) = k y := by
  have hc : ContinuousAt (fun y ↦ k y / k x) x := hk.self_of_nhds.continuousAt.div_const _
  have hsl := hc.eventually (isOpen_slitPlane.eventually_mem
    (show k x / k x ∈ slitPlane by simp [hne]))
  refine ⟨fun y ↦ Complex.log (k y / k x) + Complex.log (k x),?_⟩
  filter_upwards [hk,hsl] with y hy h
  constructor
  · have hlog : ContDiffAt ℂ ∞ Complex.log (k y / k x) := contDiffAt_log h
    exact ((hlog.restrict_scalars ℝ).contMDiffAt.comp y
      (hy.div_const (k x))).add contMDiffAt_const
  · rw [Complex.exp_add,Complex.exp_log (slitPlane_ne_zero h),Complex.exp_log hne,div_mul_cancel₀ _ hne]

end ComplexGeometry.SurfaceAnalysis.Curvature
