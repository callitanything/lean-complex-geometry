module

import ComplexGeometry.Surface.Period.Pointwise.Vanishing
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Surface.Period.Pointwise.Volume

/-!
# The integrated pairing of real two-forms
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Pointwise

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M]

local notation "J" => 𝓘(ℝ,E)
local notation "Two" => SmoothForm J M ℝ 2
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
variable (h : finrank ℂ E = 2)

/-- The real bilinear pairing obtained by integrating `β ∧ γ` in the complex orientation.
The model has complex dimension two, so the wedge is a top-degree real form. The manifold is
compact. The model and manifold lie in `Type`, matching the real and singular cohomology comparison
used for the intersection pairing. -/
def integrated (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] (h : finrank ℂ E = 2) :
    LinearMap.BilinForm ℝ (SmoothForm J M ℝ 2) :=
  LinearMap.compr₂ (SmoothForm.wedge (I:=J) (M:=M) (k:=2) (l:=2))
    (SmoothForm.integralTopFormₗ (surfaceOrientation E M h))

/-- On a compact complex surface, the pairing of real two-forms equals the integral of their
wedge in the complex orientation. The model has complex dimension two. No Hausdorff assumption is
required. -/
theorem integrated_apply (β γ : Two) :
    integrated M h β γ = integralTopForm (surfaceOrientation E M h) (RoughForm.wedge β.val γ.val) := by
  rw [integrated, LinearMap.compr₂_apply, SmoothForm.integralTopFormₗ_apply, SmoothForm.coe_wedge]

theorem integrated_comm (β γ : Two) : integrated M h β γ = integrated M h γ β := by
  rw [integrated_apply,integrated_apply,commute_two]

theorem integrated_square (β : Two) :
    integrated M h β β = integralTopForm (surfaceOrientation E M h) (surfaceSquare E β.val) := by
  rw [integrated_apply,square_wedge]

variable [T2Space M]

theorem integrated_exact {β γ : Two} (η : SmoothForm J M ℝ 1)
    (hβ : β.val = mextDeriv η.val) (hγ : mextDeriv γ.val = 0) :
    integrated M h β γ = 0 := by
  have he : IsSmoothForm J 1 η.val := η.isSmoothForm.of_le (by simp)
  have hg : IsSmoothForm J 1 γ.val := γ.isSmoothForm.of_le (by simp)
  have hL : mextDeriv (RoughForm.wedge η.val γ.val) = RoughForm.wedge β.val γ.val := by
    funext x
    ext v
    rw [mextDeriv_wedge (((isSmoothForm_def _ _).1 he).mdifferentiableAt (by simp))
      (((isSmoothForm_def _ _).1 hg).mdifferentiableAt (by simp)) v,
      hγ,RoughForm.wedge_zero_right,hβ]
    simp [Fin.cast_refl]
  rw [integrated_apply,← hL, integralTopForm_mextDeriv_eq_zero _ (he.wedge hg)
    (isClosed_tsupport _).isCompact]

end ComplexGeometry.SurfaceAnalysis.Pointwise
