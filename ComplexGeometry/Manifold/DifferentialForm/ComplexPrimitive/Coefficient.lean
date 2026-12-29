module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth coefficients of the complex differential
-/

@[expose] public noncomputable section

open scoped ContDiff Topology
open Complex Filter Function Set TauCeti

namespace ComplexGeometry.SurfaceAnalysis.Primitive
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {a : V → V →L[ℝ] ℝ} {z : V}

/-- The alternating part of the derivative in a chart. -/
def altDeriv (a : V → V →L[ℝ] ℝ) (z u v : V) : ℝ :=
  fderiv ℝ a z u v - fderiv ℝ a z v u

def InvariantAt (a : V → V →L[ℝ] ℝ) (z : V) : Prop :=
  ∀ u v, altDeriv a z (I • u) (I • v) = altDeriv a z u v

def coeff (a : V → V →L[ℝ] ℝ) (v : V) (z : V) : ℂ :=
  ((a z v : ℂ) + I * (a z (I • v) : ℂ)) * (2 : ℂ)⁻¹

theorem coeff_smooth (ha : ContDiffAt ℝ ∞ a z) (v : V) :
    ContDiffAt ℝ ∞ (coeff a v) z := by
  have hv (w : V) : ContDiffAt ℝ ∞ (fun x ↦ (a x w : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (ha.clm_apply contDiffAt_const)
  exact ((hv v).add (contDiffAt_const.mul (hv (I • v)) )).mul contDiffAt_const

theorem coeff_fderiv (ha : DifferentiableAt ℝ a z) (u v : V) :
    fderiv ℝ (coeff a v) z u =
    ((fderiv ℝ a z u v : ℂ) + I * (fderiv ℝ a z u (I • v) : ℂ)) / 2 := by
  have k (w : V) := ofRealCLM.hasFDerivAt.comp z
    (ha.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w z))
  have h := ((k v).add ((k (I • v)).const_mul I)).mul_const (2 : ℂ)⁻¹
  rw [show fderiv ℝ (coeff a v) z = _ from h.fderiv]
  simp
  ring

theorem closed (ha : DifferentiableAt ℝ a z) (hi : InvariantAt a z) (u v : V) :
    conjWirtingerDeriv (coeff a v) z u = conjWirtingerDeriv (coeff a u) z v := by
  have h := hi u v
  have g := hi (I • u) v
  simp only [altDeriv,smul_smul,I_mul_I,neg_smul,one_smul,map_neg] at h g
  have hhg : (-(fderiv ℝ a z) u) (I • v) = -(fderiv ℝ a z u (I • v)) := rfl
  rw [hhg] at g
  rw [conjWirtingerDeriv_apply,conjWirtingerDeriv_apply]
  simp only [coeff_fderiv ha,smul_eq_mul]
  have hh := congrArg Complex.ofReal h
  have gg := congrArg Complex.ofReal g
  simp only [ofReal_sub,ofReal_neg] at hh gg
  linear_combination (norm := (ring_nf; rw [I_sq]; ring)) - (1 / 4 : ℂ) * hh - (I / 4) * gg

end ComplexGeometry.SurfaceAnalysis.Primitive
