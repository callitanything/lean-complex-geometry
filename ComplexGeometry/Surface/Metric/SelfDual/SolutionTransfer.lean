module

import ComplexGeometry.Surface.Metric.SelfDual.Transfer
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Transferring a solution of the projected equation
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Hodge

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option Elab.async false
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ,F) y)]
variable (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin 4)) (o' : Manifold.Orientation 𝓘(ℝ,F) N (Fin 4))

local notation "s" => (show 2 + 2 = 4 by rfl)

def HasSolution : Prop :=
  ∀ μ : SmoothForm I M ℝ 2, (∀ η : SmoothForm I M ℝ 1,
    let δ := mextDeriv η.val - μ.val
    RoughForm.hodgeStar o s δ ≠ -δ) →
    ∃ β : SmoothForm I M ℝ 2, β.val ≠ 0 ∧ mextDeriv β.val = 0 ∧
       RoughForm.hodgeStar o s β.val = β.val

variable (φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞)

theorem solution_transfer (hg : ∀ x (v w : TangentSpace I x),
        ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v,w⟫)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (hh : HasSolution o) :
    HasSolution o' := by
  intro μ hμ
  have h : ∀ η : SmoothForm I M ℝ 1,
      let δ := mextDeriv η.val - (SmoothForm.mpullback φ φ.contMDiff μ).val
      RoughForm.hodgeStar o s δ ≠ -δ := by
    intro η δ hbad
    apply hμ (SmoothForm.mpullback φ.symm φ.symm.contMDiff η)
    apply inj φ
    rw [star_transfer φ o o' hg ho,map_neg,map_sub,←der φ.symm η,left]
    simpa only [δ,SmoothForm.coe_mpullback] using hbad
  obtain ⟨β,hne,hd,hβ⟩ := hh _ h
  refine ⟨SmoothForm.mpullback φ.symm φ.symm.contMDiff β,?_,?_,?_⟩
  · rw [SmoothForm.coe_mpullback]
    intro h
    exact hne (inj φ.symm (h.trans (map_zero _).symm))
  · rw [←der φ.symm β,hd,map_zero]
  · rw [SmoothForm.coe_mpullback]
    apply inj φ
    rw [star_transfer φ o o' hg ho,left]
    exact hβ

end ComplexGeometry.SurfaceAnalysis.Hodge
