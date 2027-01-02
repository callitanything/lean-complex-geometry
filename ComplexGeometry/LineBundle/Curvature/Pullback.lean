module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import ComplexGeometry.LineBundle.Curvature.Closedness
import ComplexGeometry.LineBundle.Curvature.Harmonic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Vanishing curvature on a curve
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
  {s t : ℝ} {u : M → ℝ}
  (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
  (he : s • a.form.val + t • b.form.val + (2 : ℝ) • ddbarForm E u = 0)

include hu he in
theorem flat_on_curve {i : ι} {j : κ} {φ : ℂ → M} {z : ℂ}
    (hφ : ∀ᶠ y in 𝓝 z, ContMDiffAt J C ∞ φ y)
    (hi : φ z ∈ L.domain i) (hj : φ z ∈ K.domain j) :
    HarmonicAt ((s • a.u i + t • b.u j + -u) ∘ φ) z := by
  have hm := ((L.domain i).isOpen.eventually_mem hi).and ((K.domain j).isOpen.eventually_mem hj)
  apply harmonic_of_zero hφ
  · filter_upwards [hm] with x hx
    exact (((contMDiffAt_const (c:=s) (I':=𝓘(ℝ))).smul (a.smooth _ _ hx.1)).add
      ((contMDiffAt_const (c:=t) (I':=𝓘(ℝ))).smul (b.smooth _ _ hx.2))).add (hu x).neg
  · filter_upwards [hm] with x hx
    have ha : ContMDiffAt R 𝓘(ℝ) 2 (s • a.u i) x :=
      ((contMDiffAt_const (c:=s) (I':=𝓘(ℝ))).smul (a.smooth _ _ hx.1)).of_le (by simp)
    have hb : ContMDiffAt R 𝓘(ℝ) 2 (t • b.u j) x :=
      ((contMDiffAt_const (c:=t) (I':=𝓘(ℝ))).smul (b.smooth _ _ hx.2)).of_le (by simp)
    rw [ddbarForm_add (ha.add hb) (show ContMDiffAt R 𝓘(ℝ) 2 (-u) x from (hu x).neg.of_le (by simp)),
      ddbarForm_add ha hb,ddbarForm_smul,ddbarForm_smul,ddbarForm_neg]
    have h := congrFun he x
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,a.form_apply hx.1,b.form_apply hx.2] at h
    apply (smul_right_injective _ (show (-2 : ℝ) ≠ 0 from by norm_num))
    dsimp only
    rw [smul_zero]
    simp only [Pi.smul_apply,Pi.neg_apply,smul_add,smul_neg]
    rw [smul_comm _ s,smul_comm _ t,neg_smul _ (ddbarForm E u x),neg_neg]
    exact h

end ComplexGeometry.SurfaceAnalysis.Curvature
