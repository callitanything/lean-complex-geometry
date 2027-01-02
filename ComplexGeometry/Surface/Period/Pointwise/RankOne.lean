module

import ComplexGeometry.Surface.Period.Pointwise.Vanishing
public import ComplexGeometry.Surface.Period.Pointwise.Volume

/-!
# Squares of forms of rank one
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis
namespace Pointwise

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] in
theorem square_of_product (μ : E [⋀^Fin 2]→L[ℝ] ℝ) (p q : E → ℝ)
    (h : ∀ u v, μ ![u,v] = p u * q v - q u * p v) :
    wedgePow μ 2 = 0 := by
  ext w
  have hc : w = ![w 0,w 1,w 2,w 3] := by funext i; fin_cases i <;> rfl
  rw [hc, wedgePow_two_apply]
  simp only [h, zero_apply]
  ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem square_rank_one (σ : RoughForm J M ℝ 2) (a : ℝ)
    (hs : ∀ x : M, ∃ f : E → ℂ, ∀ u v, σ x ![u,v] = ((star (f u)) * f v).im) :
    surfaceSquare E (a • σ) = 0 := by
  funext x
  obtain ⟨f,hf⟩ := hs x
  apply square_of_product (E:=E) ((a • σ) x) (fun u ↦ a * (f u).re) (fun u ↦ (f u).im)
  intro u v
  change a * σ x ![u,v] = _
  rw [hf]
  simp only [Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem trace_zero_of_square [CompactSpace M] [T2Space M] (h : finrank ℂ E = 2)
    {β σ : RoughForm J M ℝ 2} {η : RoughForm J M ℝ 1} {a : ℝ}
    (hb : IsSmoothForm J 1 β) (hs : IsSmoothForm J 1 (a • σ))
    (he : IsSmoothForm J 1 η)
    (hb' : mextDeriv β = 0) (hs' : mextDeriv (a • σ) = 0)
    (hr : ∀ x : M, ∃ f : E → ℂ, ∀ u v, σ x ![u,v] = ((star (f u)) * f v).im)
    (hx : β = mextDeriv η + a • σ)
    (hw : ∀ x, Invariant (E:=E) (β x))
    {ι : Type*} [Fintype ι] (e : ι → M → E)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (ht : ∀ x, ∑ i, β x ![e i x,I • e i x] = 0) : β = 0 :=
  trace_vanish h hb hs he hb' hs' (square_rank_one σ a hr) hx hw e hspan ht

end Pointwise
end ComplexGeometry.SurfaceAnalysis
