module

public import ComplexGeometry.Surface.Period.Pointwise.Volume
import ComplexGeometry.Surface.Period.Pointwise.Vanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import ComplexGeometry.Manifold.DifferentialOperator.Index.Cokernel
public import ComplexGeometry.Surface.Period.Potential.Curvature

/-!
# Smoothness and the trace criterion for an exact correction
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable {ι : Type} [Fintype ι] (e : ι → M → E)

def formTrace (β : RoughForm J M ℝ 2) : M → ℝ :=
  fun x ↦ ∑ i, β x ![e i x,I • e i x]

omit [FiniteDimensional ℂ E] [T2Space M] in
theorem derivative_smooth (θ : SmoothForm J M ℝ 1) :
    IsSmoothForm J ∞ (mextDeriv θ.val) ∧ mextDeriv (mextDeriv θ.val) = 0 := by
  refine ⟨?_,mextDeriv_mextDeriv θ.val ((isSmoothBundleForm_def _ _).mpr
    (θ.isSmoothForm.contMDiff.of_le (by simp)))⟩
  rw [← mextDerivₗ_apply]
  exact SmoothForm.isSmoothForm _

theorem trace_zero_of_sum [CompactSpace M] (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (θ : SmoothForm J M ℝ 1)
    {σ : RoughForm J M ℝ 2} {δ : RoughForm J M ℝ 2}
    (hs : IsSmoothForm J ∞ σ) (hc : mextDeriv σ = 0) (hz : surfaceSquare E σ = 0)
    (he : δ = mextDeriv θ.val + σ)
    (hv : ∀ x, Invariant (E:=E) (δ x)) (ht : formTrace e δ = 0) : δ = 0 := by
  obtain ⟨hθ,hd⟩ := derivative_smooth θ
  have h₁ := hθ.of_le (show 1 ≤ ∞ by simp)
  have h₂ := hs.of_le (show 1 ≤ ∞ by simp)
  refine trace_vanish h ?_ h₂ (θ.isSmoothForm.of_le (by simp))
    ?_ hc hz he hv e hspan (fun x ↦ congrFun ht x)
  · rw [he]
    exact h₁.add h₂
  · rw [he, h₁.mextDeriv_add h₂,hd,hc,add_zero]

theorem trace_zero_of_exact [CompactSpace M] (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (θ : SmoothForm J M ℝ 1) {δ : RoughForm J M ℝ 2} (he : δ = mextDeriv θ.val)
    (hv : ∀ x, Invariant (E:=E) (δ x)) (ht : formTrace e δ = 0) : δ = 0 := by
  refine trace_zero_of_sum e h hspan θ (σ:=0) (IsSmoothForm.zero _) (by simp)
    ?_ (by rw [add_zero,he]) hv ht
  rw [square_wedge,RoughForm.wedge_zero_right]

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem trace_form_combo {β γ : RoughForm J M ℝ 2}
    (a b : ℝ) : formTrace e (a • β + b • γ) =
        a • formTrace e β + b • formTrace e γ := by
  funext x
  simp [formTrace, Finset.sum_add_distrib, Finset.mul_sum]

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem invariant_combo {β γ : RoughForm J M ℝ 2}
    (a b : ℝ) (h : ∀ x, Invariant (E:=E) (β x)) (k : ∀ x, Invariant (E:=E) (γ x)) :
    ∀ x, Invariant (E:=E) ((a • β + b • γ) x) := by
  intro x v w
  change a * β x ![I • v, I • w] + b * γ x ![I • v, I • w] =
    a * β x ![v,w] + b * γ x ![v,w]
  exact congrArg₂ (fun s t : ℝ ↦ a * s + b * t) (h x v w) (k x v w)

end ComplexGeometry.SurfaceAnalysis.Potentials
