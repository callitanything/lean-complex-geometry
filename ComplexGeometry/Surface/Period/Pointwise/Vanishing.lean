module

public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Commutativity of wedge products and vanishing trace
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

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem square_wedge (β : RoughForm J M ℝ 2) :
    surfaceSquare E β = β.wedge β := by
  funext x
  rw [RoughForm.wedge_def,RoughForm.wedgeWith_apply']
  exact wedgePow_two_eq (β x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem commute_two (β γ : RoughForm J M ℝ 2) :
    β.wedge γ = γ.wedge β := by
  funext x
  ext p
  rw [RoughForm.wedge_comm β γ x p]
  norm_num [Fin.cast_refl]

omit [FiniteDimensional ℂ E] in
theorem square_of_add_exact {β σ : RoughForm J M ℝ 2} {η : RoughForm J M ℝ 1}
    (hb : IsSmoothForm J 1 β) (hs : IsSmoothForm J 1 σ)
    (he : IsSmoothForm J 1 η)
    (hb' : mextDeriv β = 0) (hs' : mextDeriv σ = 0)
    (hz : surfaceSquare E σ = 0) (hx : β = mextDeriv η + σ) :
    surfaceSquare E β = mextDeriv (η.wedge (β + σ)) := by
  have hcl : mextDeriv (β + σ) = 0 := by
    rw [hb.mextDeriv_add hs,hb',hs',add_zero]
  have hL : mextDeriv (η.wedge (β + σ)) = (mextDeriv η).wedge (β + σ) := by
    funext x
    ext v
    rw [mextDeriv_wedge (((isSmoothForm_def _ _).1 he).mdifferentiableAt (by simp))
      (((isSmoothForm_def _ _).1 (hb.add hs)).mdifferentiableAt (by simp)) v,
      hcl,RoughForm.wedge_zero_right]
    simp [Fin.cast_refl]
  rw [square_wedge] at hz
  rw [hL,square_wedge,RoughForm.wedge_add_right]
  have hlast : (mextDeriv η).wedge σ = σ.wedge β := by
    rw [hx,RoughForm.wedge_add_right,hz,add_zero,commute_two]
  rw [hlast, ← RoughForm.wedge_add_left, ← hx]

theorem trace_vanish [CompactSpace M] [T2Space M] (h : finrank ℂ E = 2)
    {β σ : RoughForm J M ℝ 2} {η : RoughForm J M ℝ 1}
    (hb : IsSmoothForm J 1 β) (hs : IsSmoothForm J 1 σ)
    (he : IsSmoothForm J 1 η)
    (hb' : mextDeriv β = 0) (hs' : mextDeriv σ = 0)
    (hz : surfaceSquare E σ = 0) (hx : β = mextDeriv η + σ)
    (hw : ∀ x, Invariant (E:=E) (β x))
    {ι : Type*} [Fintype ι] (e : ι → M → E)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (ht : ∀ x, ∑ i, β x ![e i x,I • e i x] = 0) : β = 0 := by
  by_contra hn
  have hcont : IsSmoothForm J 0 (surfaceSquare E β) := by
    rw [square_wedge]
    exact (hb.wedge hb).of_le (by simp)
  have hneg := trace_integral h β hw hcont e hspan ht hn
  have hsquare := square_of_add_exact hb hs he hb' hs' hz hx
  rw [hsquare, integralTopForm_mextDeriv_eq_zero _ (he.wedge (hb.add hs))
    (isClosed_tsupport _).isCompact] at hneg
  exact (lt_irrefl _ hneg)

end Pointwise
end ComplexGeometry.SurfaceAnalysis
