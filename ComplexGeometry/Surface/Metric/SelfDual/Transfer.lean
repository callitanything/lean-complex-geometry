module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Transferring the Hodge star between metrics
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

variable (φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem left {k : ℕ} (α : RoughForm I M ℝ k) :
    mpullback I J φ (mpullback J I φ.symm α) = α := by
  have hc := mpullback_comp (φ.contMDiff.mdifferentiable (by simp))
    (φ.symm.contMDiff.mdifferentiable (by simp)) α
  have hi : (⇑φ.symm) ∘ φ = id := funext φ.symm_apply_apply
  rwa [hi,mpullback_id,eq_comm] at hc

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem inj {k : ℕ} : Injective (mpullback (k:=k) (F:=ℝ) I J φ) :=
  fun α β h ↦ by
    have ha := left φ.symm α
    have hb := left φ.symm β
    rw [←ha,←hb]
    exact congrArg (mpullback J I φ.symm) h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem der {k : ℕ} (α : SmoothForm J N ℝ k) :
    mpullback I J φ (mextDeriv α.val) =
    mextDeriv (SmoothForm.mpullback φ φ.contMDiff α).val := by
  rw [SmoothForm.coe_mpullback]
  exact mpullback_mextDeriv (φ.contMDiff.of_le (by simp))
    ((isSmoothBundleForm_def 1 α.val).mpr (α.contMDiff.of_le (by simp)))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ,F) y)]
variable (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin 4)) (o' : Manifold.Orientation 𝓘(ℝ,F) N (Fin 4))

local notation "s" => (show 2 + 2 = 4 by rfl)

theorem star_transfer (hg : ∀ x (v w : TangentSpace I x),
        ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v,w⟫)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (α : RoughForm J N ℝ 2) :
    mpullback I J φ (RoughForm.hodgeStar o' s α) =
      RoughForm.hodgeStar o s (mpullback I J φ α) := by
  funext x
  obtain ⟨p,hp⟩ := exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible
    (φ.isInvertible_mfderiv (by simp)) (hg x)
  have he : p.toLinearIsometry.toContinuousLinearMap = mfderiv I J φ x :=
    ContinuousLinearMap.ext hp
  have hor : _root_.Orientation.map (Fin 4) p.toLinearEquiv (o.orientationAt x) =
      o'.orientationAt (φ x) := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' φ x
    p.toContinuousLinearEquiv he).mp (ho x)
  let _ := o.fact_finrank_tangentSpace x
  let _ := o'.fact_finrank_tangentSpace (φ x)
  have h := (o.orientationAt x).formHodgeStar_compContinuousLinearMap p
    (show 2+2 = _ from (o.fact_finrank_tangentSpace x).out.symm)
    (show 2+2 = _ from (o'.fact_finrank_tangentSpace (φ x)).out.symm) (α (φ x))
  rw [hor,he] at h
  simpa only [RoughForm.hodgeStar_apply,mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] using h

end ComplexGeometry.SurfaceAnalysis.Hodge
