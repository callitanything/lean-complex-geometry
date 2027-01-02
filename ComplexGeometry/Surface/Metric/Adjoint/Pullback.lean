module

public import ComplexGeometry.Surface.Metric.SelfDual.Transfer
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import ComplexGeometry.Surface.Metric.Adjoint.Forms
public import ComplexGeometry.Surface.Period.Trace.Charts

/-!
# Transport of the adjoint and its dual
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
open ComplexGeometry.SurfaceAnalysis.Hodge TauCeti.SeibergWitten
namespace ComplexGeometry.SurfaceAnalysis.Adjoint

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 220000
set_option Elab.async false

variable (φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞)
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ,F) y)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ,F) y)]
variable (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2 + 2))) (o' : Manifold.Orientation 𝓘(ℝ,F) N (Fin (2 + 2)))

variable (hg : ∀ x (v w : TangentSpace 𝓘(ℝ,E) x),
  ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) φ x v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) φ x w⟫ = ⟪v,w⟫)
  (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)

local notation "W₁" => (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms o)
local notation "W₂" => (SmoothForm J N ℝ 0 × SmoothForm.selfDualForms o')
omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F fun y : N ↦ TangentSpace 𝓘(ℝ, F) y] in
theorem star_three (hg : ∀ x (v w : TangentSpace I x),
        ⟪mfderiv I J φ x v, mfderiv I J φ x w⟫ = ⟪v,w⟫)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (α : RoughForm J N ℝ 3) :
    mpullback I J φ (RoughForm.hodgeStar o' (show 3 + 1 = 4 from rfl) α) =
      RoughForm.hodgeStar o (show 3 + 1 = 4 from rfl) (mpullback I J φ α) := by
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
    (show 3+1 = _ from (o.fact_finrank_tangentSpace x).out.symm)
    (show 3+1 = _ from (o'.fact_finrank_tangentSpace (φ x)).out.symm) (α (φ x))
  rw [hor,he] at h
  simpa only [RoughForm.hodgeStar_apply,mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] using h

def pull (k : ℕ) : SmoothForm J N ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ k where
  __ := SmoothForm.mpullback φ φ.contMDiff
  invFun := SmoothForm.mpullback φ.symm φ.symm.contMDiff
  left_inv α := by
    apply Subtype.ext
    change (SmoothForm.mpullback φ.symm φ.symm.contMDiff (SmoothForm.mpullback φ φ.contMDiff α)).val = α.val
    simp only [SmoothForm.coe_mpullback]
    exact Hodge.left φ.symm α.val
  right_inv α := by
    apply Subtype.ext
    change (SmoothForm.mpullback φ φ.contMDiff (SmoothForm.mpullback φ.symm φ.symm.contMDiff α)).val = α.val
    simp only [SmoothForm.coe_mpullback]
    exact Hodge.left φ α.val

include hg ho in
def pullDual : SmoothForm.selfDualForms o' ≃ₗ[ℝ] SmoothForm.selfDualForms o :=
  (pull φ 2).submoduleMap (SmoothForm.selfDualForms o') |>.trans
    (LinearEquiv.ofEq _ _ (by
      ext α
      rw [Submodule.mem_map_equiv, SmoothForm.coe_mem_selfDualForms_iff.symm,
        SmoothForm.coe_mem_selfDualForms_iff.symm, RoughForm.mem_selfDualForms,
        RoughForm.mem_selfDualForms]
      rw [← (Hodge.inj φ).eq_iff, Hodge.star_transfer φ o o' hg ho]
      have h : mpullback I J φ ((pull φ 2).symm α).val = α.val :=
        by
          rw [← SmoothForm.coe_mpullback _ φ.contMDiff]
          exact congrArg Subtype.val ((pull φ 2).apply_symm_apply α)
      rw [h]))

include hg ho in
def pullPair : W₂ ≃ₗ[ℝ] W₁ :=
  (pull φ 0).prodCongr (pullDual φ o o' hg ho)

theorem pullPair_apply (a : W₂) :
    (pullPair φ o o' hg ho a).1 = SmoothForm.mpullback φ φ.contMDiff a.1 ∧
      ((pullPair φ o o' hg ho a).2 : SmoothForm I M ℝ 2) =
        SmoothForm.mpullback φ φ.contMDiff a.2 := ⟨rfl,rfl⟩

end ComplexGeometry.SurfaceAnalysis.Adjoint
