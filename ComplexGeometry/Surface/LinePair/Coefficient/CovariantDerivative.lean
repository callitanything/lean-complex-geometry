module

import ComplexGeometry.Surface.LinePair.Coefficient.Evaluation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Closedness and the Cauchy–Riemann equations
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)
local notation "J₀" => SmoothAlmostComplexStructure.ofComplexManifold E M

open Filter Set ComplexGeometry.SurfaceAnalysis.Potentials SmoothForm
open scoped Topology
local notation "Zf" => C^∞⟮D, M; 𝓘(ℝ,ℂ), ℂ⟯
local notation "L1" => SmoothForm D M ℝ 1
local notation "L2" => SmoothForm D M ℝ 2
local notation "R" => SmoothAlmostComplexStructure.covectorComplexStructure J₀

local notation "V₂" => Fin 2 → Zf
local notation "A₂" => Fin 2 → Fin 2 → L1
local notation "L3" => SmoothForm D M ℝ 3
local notation "L4" => SmoothForm D M ℝ 4

open ComplexGeometry ComplexGeometry.SurfaceAnalysis.Primitive
local notation "CM" => 𝓘(ℂ,E)

def cov {k : ℕ} (p : E → M) (η : SmoothForm D M ℝ k) :
    E → E [⋀^Fin k]→L[ℝ] ℝ := mpullback D D p η.val

def tr (p : E → M) (z : E) : E →L[ℂ] E := mfderiv CM CM p z

variable {p : E → M} {z : E}

omit [FiniteDimensional ℂ E] in
theorem cov_val {k : ℕ} (η : SmoothForm D M ℝ k) (hp : ContMDiffAt CM CM ∞ p z)
    (v : Fin k → E) :
    cov p η z v = η.val (p z) (tr p z ∘ v) := by
  trans η.val (p z) (fun i ↦ mfderiv D D p z (v i))
  · exact TauCeti.mpullback_apply (I:=D) p η.val z v
  congr 1
  funext i
  exact mfderiv_real_apply hp (v i)

omit [FiniteDimensional ℂ E] in
theorem cov_three (η : L3) (hp : ContMDiffAt CM CM ∞ p z) (u v w : E) :
    cov p η z ![u,v,w] = η.val (p z) ![tr p z u,tr p z v,tr p z w] := by
  rw [cov_val η hp]
  congr 1
  ext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℂ E] in
theorem cov_two (η : L2) (hp : ContMDiffAt CM CM ∞ p z) (u v : E) :
    cov p η z ![u,v] = η.val (p z) ![tr p z u,tr p z v] := by
  rw [cov_val η hp]
  congr 1
  ext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℂ E] in
theorem cov_smooth {k : ℕ} (η : SmoothForm D M ℝ k)
    (hp : ContMDiffAt CM CM ∞ p z) : ContDiffAt ℝ ∞ (cov p η) z := by
  have h := (η.isSmoothForm.contMDiff (p z)).mpullback_form (contMDiffAt_real hp) (by simp)
  exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (φ:=mpullback D D p η.val) (s:=univ) h.contMDiffWithinAt).contDiffAt univ_mem

omit [FiniteDimensional ℂ E] in
theorem cov_closed {η : L3} (h : mextDerivₗ D 3 η = 0)
    (hp : ContMDiffAt CM CM ∞ p z) : extDeriv (cov p η) z = 0 := by
  have ht := mpullback_mextDeriv_at (φ:=η.val) ((contMDiffAt_real hp).of_le (m:=2) (by simp))
    ((η.isSmoothForm.contMDiff (p z)).of_le (by simp))
  unfold cov
  rw [← mextDeriv_eq_extDeriv,← ht,← mextDerivₗ_apply,h]
  ext v
  rw [TauCeti.mpullback_apply]
  rfl

omit [FiniteDimensional ℂ E] in
theorem closed_CR {η : L3} (h : mextDerivₗ D 3 η = 0)
    (hp : ContMDiffAt CM CM ∞ p z) {u v : E} {g : E → ℂ}
    (e₀ : ∀ᶠ y in 𝓝 z, cov p η y ![I • u,v,I • v] = 0)
    (e₁ : ∀ᶠ y in 𝓝 z, cov p η y ![u,v,I • v] = 0)
    (e₂ : ∀ᶠ y in 𝓝 z, cov p η y ![u,I • u,I • v] = -(g y).re)
    (e₃ : ∀ᶠ y in 𝓝 z, cov p η y ![u,I • u,v] = -(g y).im) :
    fderiv ℝ (imCLM ∘ g) z (I • v) = fderiv ℝ (reCLM ∘ g) z v := by
  have ht := alt_four ((cov_smooth η hp).differentiableAt (by simp)) u (I • u) v (I • v)
  have h₀ : (fun y ↦ cov p η y ![I • u,v,I • v]) =ᶠ[𝓝 z] fun _ ↦ (0:ℝ) := e₀
  have h₁ : (fun y ↦ cov p η y ![u,v,I • v]) =ᶠ[𝓝 z] fun _ ↦ (0:ℝ) := e₁
  have h₂ : (fun y ↦ cov p η y ![u,I • u,I • v]) =ᶠ[𝓝 z] -(reCLM ∘ g) := e₂
  have h₃ : (fun y ↦ cov p η y ![u,I • u,v]) =ᶠ[𝓝 z] -(imCLM ∘ g) := e₃
  rw [cov_closed h hp,h₀.fderiv_eq,h₁.fderiv_eq,h₂.fderiv_eq,h₃.fderiv_eq] at ht
  simp at ht
  linarith

end ComplexGeometry.SurfaceAnalysis.Twist
