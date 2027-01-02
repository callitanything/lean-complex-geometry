module

public import ComplexGeometry.Surface.Period.Pointwise.Integral
import ComplexGeometry.Surface.Period.Trace.Criterion
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# Exact changes of representatives and the support of a pairing
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Pointwise
open ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓘(ℝ,E)
local notation "Two" => SmoothForm J M ℝ 2
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
variable (h : finrank ℂ E = 2)

local notation "One" => SmoothForm J M ℝ 1
local notation "Z" => closedForms J M 2
local notation "D" => mextDerivₗ J (F:=ℝ) 1

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem derivative_closed (η : One) : D η ∈ Z := by
  rw [mem_closedForms,mextDerivₗ_apply]
  exact (derivative_smooth η).2

theorem exact_pair {β : Two} (hβ : β ∈ Z) (η : One) :
    integrated M h (D η) β = 0 :=
  integrated_exact h η (mextDerivₗ_apply J 1 η) ((mem_closedForms J β).mp hβ)

theorem shift_pair {β γ : Two} (hβ : β ∈ Z) (hγ : γ ∈ Z) (η θ : One) :
    integrated M h (β + D η) (γ + D θ) = integrated M h β γ := by
  rw [map_add (integrated M h),LinearMap.add_apply,exact_pair h ((closedForms J M 2).add_mem hγ (derivative_closed θ)) η,
    add_zero,map_add,integrated_comm h β (D θ),exact_pair h hβ θ,add_zero]

theorem supported_pair {β γ : Two} (hβ : β ∈ Z) (hγ : γ ∈ Z)
    (η θ : One) (hs : ∀ x : M, (β + D η).val x = 0 ∨ (γ + D θ).val x = 0) :
    integrated M h β γ = 0 := by
  have hw : SmoothForm.wedge (β + D η) (γ + D θ) = 0 := by
    apply Subtype.ext
    rw [SmoothForm.coe_wedge,Submodule.coe_zero]
    funext x
    ext v
    rw [RoughForm.wedge_apply]
    rcases hs x with hx | hx <;> rw [hx] <;> simp
  rw [← shift_pair h hβ hγ η θ,integrated,LinearMap.compr₂_apply,hw,_root_.map_zero]

end ComplexGeometry.SurfaceAnalysis.Pointwise
