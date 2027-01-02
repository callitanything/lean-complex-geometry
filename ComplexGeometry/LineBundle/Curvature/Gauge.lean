module

import ComplexGeometry.LineBundle.Curvature.Logarithm
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ComplexGeometry.Surface.Period.Potential.Splitting
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# A change of gauge for local weights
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

def gauge (u : M → ℝ) (z : M → ℂ) (y : M) := ((z y).im : ℂ) + I * u y

omit [TopologicalSpace M] in
@[simp]
theorem gauge_im (u : M → ℝ) (z : M → ℂ) : imCLM ∘ gauge u z = u := by
  funext y
  change (gauge u z y).im = u y
  simp [gauge]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem gauge_smooth {u : M → ℝ} {z : M → ℂ}
    (hu : ContMDiffAt R 𝓘(ℝ) ∞ u x) (hz : ContMDiffAt R D ∞ z x) :
    ContMDiffAt R D ∞ (gauge u z) x :=
  (ofRealCLM.contMDiffAt.comp x (imCLM.contMDiffAt.comp x hz)).add
    (contMDiffAt_const.mul (ofRealCLM.contMDiffAt.comp x hu))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem change_gauge {u v : M → ℝ} {z w G : M → ℂ}
    (hz : ContinuousAt z x) (hw : ContinuousAt w x)
    (hG : ContMDiffAt C J ∞ G x)
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (w y) = G y * Complex.exp (z y))
    (hu : ∀ᶠ y in 𝓝 x, u y = v y + Real.log ‖G y‖) :
    ContMDiffAt C J ∞ (gauge v w - gauge u z) x := by
  have hh : (fun y ↦ Complex.exp ((w-z) y)) =ᶠ[𝓝 x] G := by
    filter_upwards [he] with y hy
    rw [Pi.sub_apply, Complex.exp_sub,hy,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have h := lift_holomorphic (hw.sub hz) hh hG
  refine (contMDiffAt_const (c:=-I) |>.mul h).congr_of_eventuallyEq ?_
  filter_upwards [hh,hu] with y hy hu'
  rw [←hy,Complex.norm_exp,Real.log_exp] at hu'
  simp only [Pi.sub_apply, Complex.sub_re] at hu'
  simp only [Pi.sub_apply,gauge,hu']
  apply Complex.ext <;> simp

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem defect_change {u v : M → ℝ} {z w G : M → ℂ}
    (hz : ContMDiffAt R D ∞ z x) (hw : ContMDiffAt R D ∞ w x)
    (hg : ContMDiffAt C J ∞ G x)
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (w y) = G y * Complex.exp (z y))
    (hs : ContMDiffAt R 𝓘(ℝ) ∞ u x) (ht : ContMDiffAt R 𝓘(ℝ) ∞ v x)
    (hu : ∀ᶠ y in 𝓝 x, u y = v y + Real.log ‖G y‖) :
    defect E (gauge v w) x = defect E (gauge u z) x := by
  have h := defect_zero (change_gauge hz.continuousAt hw.continuousAt hg he hu)
  rw [defect_sub (gauge_smooth ht hw) (gauge_smooth hs hz),sub_eq_zero] at h
  exact h

end ComplexGeometry.SurfaceAnalysis.Curvature
