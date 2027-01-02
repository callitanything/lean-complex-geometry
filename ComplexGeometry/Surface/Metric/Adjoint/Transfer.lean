module

import ComplexGeometry.Surface.Metric.Adjoint.Naturality
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Transferring the equation for a pair of sections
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

/-- Every smooth bundle map perturbing the two copies of the formal adjoint
leaves a nonzero kernel, stated intrinsically on forms. -/
def PairDefect : Prop :=
  ∀ Z : W₁ × W₁ →ₗ[ℝ] SmoothForm I M ℝ 1 × SmoothForm I M ℝ 1,
    (∀ (f : C^∞⟮I, M; ℝ⟯) (s : W₁ × W₁),
      Z (Prod.map (deformationTargetMulRight o (SmoothForm.ofFunction f))
        (deformationTargetMulRight o (SmoothForm.ofFunction f)) s) =
      Prod.map (SmoothForm.funSMulₗ f) (SmoothForm.funSMulₗ f) (Z s)) →
    ∃ u : W₁ × W₁, u ≠ 0 ∧
      (asdDeformationFormalAdjoint o u.1, asdDeformationFormalAdjoint o u.2) + Z u = 0

include hg ho in
theorem pair_defect_transfer (h : PairDefect o) : PairDefect o' := by
  intro Z hZ
  let pw := pullPair φ o o' hg ho
  let w := pw.prodCongr pw
  let a := (pull φ 1).prodCongr (pull φ 1)
  let T := a.toLinearMap ∘ₗ Z ∘ₗ w.symm.toLinearMap
  have hT (f : C^∞⟮I, M; ℝ⟯) (s : W₁ × W₁) :
      T (Prod.map (deformationTargetMulRight o (SmoothForm.ofFunction f))
        (deformationTargetMulRight o (SmoothForm.ofFunction f)) s) =
      Prod.map (SmoothForm.funSMulₗ f) (SmoothForm.funSMulₗ f) (T s) := by
    obtain ⟨v,rfl⟩ := w.surjective s
    let m := deformationTargetMulRight o (SmoothForm.ofFunction f)
    let n := deformationTargetMulRight o' (SmoothForm.ofFunction (back φ f))
    have he : Prod.map m m (w v) = w (Prod.map n n v) :=
      Prod.ext (pull_pair_smul φ o o' hg ho f v.1).symm
        (pull_pair_smul φ o o' hg ho f v.2).symm
    rw [he]
    simp only [T,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
      n,hZ,a,LinearEquiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,pull_smul]
    rfl
  obtain ⟨v,hv,hv'⟩ := h T hT
  obtain ⟨s,rfl⟩ := w.surjective v
  refine ⟨s,fun hz ↦ hv (by rw [hz,map_zero]),a.injective ?_⟩
  rw [map_zero, map_add]
  simp only [T,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    at hv'
  simpa only [w,a,pw,LinearEquiv.prodCongr_apply,pull_adjoint φ o o' hg ho] using hv'

end ComplexGeometry.SurfaceAnalysis.Adjoint
