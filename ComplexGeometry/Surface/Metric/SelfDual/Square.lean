module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# A positive square for the induced form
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

open ContinuousAlternatingMap

theorem square_pos [CompactSpace M] [T2Space M] (β : SmoothForm I M ℝ 2)
    (hne : β.val ≠ 0) (hβ : RoughForm.hodgeStar o s β.val = β.val) :
    0 < integralTopForm o (RoughForm.wedge β.val β.val) := by
  have hsm : IsSmoothForm I 0 (RoughForm.wedge β.val β.val) := by
    exact (β.isSmoothForm.wedge β.isSmoothForm).of_le (by simp)
  apply integralTopForm_pos o hsm (isClosed_tsupport _).isCompact
  · intro x c hc
    rw [RoughForm.wedge_self_apply_eq_alternatingFormInner_hodgeStar, hβ]
    exact mul_nonneg (alternatingFormInner_self_nonneg _) (riemannianVolumeForm_apply_pos o x c hc).le
  · obtain ⟨x,hx⟩ : ∃ x, β.val x ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    let _ := o.fact_finrank_tangentSpace x
    let b := (o.orientationAt x).finOrthonormalBasis (NeZero.pos 4) Fact.out
    have hb : b.toBasis.orientation = o.orientationAt x := by simp [b]
    refine ⟨x,b.toBasis,hb,?_⟩
    rw [RoughForm.wedge_self_apply_eq_alternatingFormInner_hodgeStar, hβ]
    exact mul_pos ((alternatingFormInner_self_nonneg _).lt_of_ne
      (Ne.symm (mt alternatingFormInner_self_eq_zero.1 hx)))
      (riemannianVolumeForm_apply_pos o x b.toBasis hb)

end ComplexGeometry.SurfaceAnalysis.Hodge
