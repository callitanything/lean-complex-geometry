module

public import ComplexGeometry.Surface.Period.Trace.Comparison
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Surface.Period.Pointwise.Integral
import ComplexGeometry.Surface.Period.Pointwise.Support
import ComplexGeometry.Surface.Period.Pointwise.Vanishing
import ComplexGeometry.Surface.Period.Potential.RealDC

/-!
# Strict negativity at trace zero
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

theorem integrated_strict {β γ : Two} (hβ : β ∈ Z) (hγ : γ ∈ Z)
    (hi : ∀ x, Invariant (E:=E) (β.val x)) (hj : ∀ x, Invariant (E:=E) (γ.val x))
    {ι : Type} [Fintype ι] (e : ι → M → E)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (hp : SolvesTraces e)
    (hfree : ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → ∀ u : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u →
      s • β.val + t • γ.val + (2 : ℝ) • ddbarForm E u ≠ 0) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
      integrated M h (s • β + t • γ) (s • β + t • γ) < 0 := by
  obtain ⟨s,t,hst,u,hu,he⟩ := hp β.val γ.val β.isSmoothForm γ.isSmoothForm
  obtain ⟨η,-,hd⟩ := exists_real_dC hu
  have hc : s • β + t • γ ∈ Z := (closedForms J M 2).add_mem
    ((closedForms J M 2).smul_mem s hβ) ((closedForms J M 2).smul_mem t hγ)
  refine ⟨s,t,hst,?_⟩
  rw [← shift_pair h hc hc η η]
  let F : Two := s • β + t • γ + D η
  have hv : F.val = s • β.val + t • γ.val + (2 : ℝ) • ddbarForm E u := by
    simp only [F,Submodule.coe_add,Submodule.coe_smul_of_tower,mextDerivₗ_apply,hd]
  change integrated M h F F < 0
  rw [integrated_square]
  have hn : F.val ≠ 0 := hv.symm ▸ (hfree s t hst u hu)
  refine trace_integral h F.val ?_ ?_ e hspan ?_ hn
  · rw [hv]
    have hw := invariant_combo (β:=s • β.val + t • γ.val) (γ:=ddbarForm E u)
      1 2 (invariant_combo s t hi hj) (fun x ↦ ddbarForm_apply_I_smul _ x)
    rwa [one_smul] at hw
  · rw [square_wedge]
    exact (F.isSmoothForm.wedge F.isSmoothForm).of_le (by simp)
  · rw [hv]
    exact fun x ↦ congrFun he x

end ComplexGeometry.SurfaceAnalysis.Pointwise
