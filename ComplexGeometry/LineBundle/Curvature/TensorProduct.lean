module

public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.LineBundle.Section.Operations
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Curvature under tensor products and integral powers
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

variable {ι : Type*} {L : LineCocycle E M ι} (a : Weight L)
variable [T2Space M]

variable {κ : Type*} {K : LineCocycle E M κ} (b : Weight K)
namespace Weight

def tensor : Weight (L.tensor K) where
  u i := a.u i.1 + b.u i.2
  smooth i x hi := (a.smooth i.1 x hi.1).add (b.smooth i.2 x hi.2)
  glue i j x hi hj := by
    change a.u i.1 x + b.u i.2 x = (a.u j.1 x + b.u j.2 x) +
      Real.log ‖L.factor i.1 j.1 x * K.factor i.2 j.2 x‖
    rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (L.factor_ne_zero hi.1 hj.1))
      (norm_ne_zero_iff.mpr (K.factor_ne_zero hi.2 hj.2)),
      a.glue _ _ x hi.1 hj.1,b.glue _ _ x hi.2 hj.2]
    abel

def power (m : ℤ) : Weight (L.power m) where
  u i := (m : ℝ) • a.u i
  smooth i x hx := (contMDiffAt_const (c:=(m : ℝ))).mul (a.smooth i x hx)
  glue i j x hi hj := by
    change (m : ℝ) * a.u i x = (m : ℝ) * a.u j x + Real.log ‖L.factor i j x ^ m‖
    rw [a.glue _ _ x hi hj,norm_zpow,Real.log_zpow,mul_add]

theorem form_tensor : (a.tensor b).form = a.form + b.form := by
  apply Subtype.ext
  funext x
  change (a.tensor b).form.val x = a.form.val x + b.form.val x
  rw [(a.tensor b).form_apply ((L.tensor K).mem_domain x),
    a.form_apply (L.mem_domain x),b.form_apply (K.mem_domain x)]
  dsimp only [tensor,LineCocycle.tensor]
  rw [ddbarForm_add ((a.smooth _ x (L.mem_domain x)).of_le (by simp))
    ((b.smooth _ x (K.mem_domain x)).of_le (by simp)),smul_add]

theorem form_power (m : ℤ) : (a.power m).form = (m : ℝ) • a.form := by
  apply Subtype.ext
  funext x
  change (a.power m).form.val x = (m : ℝ) • a.form.val x
  rw [(a.power m).form_apply ((L.power m).mem_domain x),a.form_apply (L.mem_domain x)]
  dsimp only [power,LineCocycle.power]
  rw [ddbarForm_smul,Pi.smul_apply,smul_comm]

end Weight
end ComplexGeometry.SurfaceAnalysis.Curvature
