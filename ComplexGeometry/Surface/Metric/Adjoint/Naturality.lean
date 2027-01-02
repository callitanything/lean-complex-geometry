module

public import ComplexGeometry.Surface.Metric.Adjoint.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Compatibility of pullback with the adjoint and scalar multiplication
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

local notation "pW" => pullPair φ o o' hg ho

omit [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [RiemannianBundle fun y : N ↦ TangentSpace 𝓘(ℝ, F) y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F fun y : N ↦ TangentSpace 𝓘(ℝ, F) y] in
theorem pull_apply {k : ℕ} (u : SmoothForm J N ℝ k) :
    pull φ k u = SmoothForm.mpullback φ φ.contMDiff u := rfl

theorem pull_adjoint (a : W₂) :
    pull φ 1 (asdDeformationFormalAdjoint o' a) =
      asdDeformationFormalAdjoint o (pW a) := by
  obtain ⟨ha,hb⟩ := pullPair_apply φ o o' hg ho a
  have hstar (β : SmoothForm J N ℝ 3) : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.hodgeStar o' (show 3+1=4 from rfl) β) =
        SmoothForm.hodgeStar o (show 3+1=4 from rfl) (SmoothForm.mpullback φ φ.contMDiff β) := by
    apply Subtype.ext
    simp only [SmoothForm.coe_mpullback,SmoothForm.coe_hodgeStar]
    exact star_three φ o o' hg ho _
  rw [pull_apply, asdDeformationFormalAdjoint_apply, asdDeformationFormalAdjoint_apply,
    map_add, map_neg, map_smul, ha, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.codifferential_apply o _ (show 2+1+1=4 from rfl),
    SmoothForm.codifferential_apply o' _ (show 2+1+1=4 from rfl),
    SmoothForm.mem_selfDualForms.mp a.2.property,
    SmoothForm.mem_selfDualForms.mp (pW a).2.property, hb, map_smul,hstar,
    SmoothForm.mextDerivₗ_mpullback]

def back (g : C^∞⟮I, M; ℝ⟯) : C^∞⟮J, N; ℝ⟯ :=
  ⟨g ∘ φ.symm,g.contMDiff.comp φ.symm.contMDiff⟩

omit [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [RiemannianBundle fun y : N ↦ TangentSpace 𝓘(ℝ, F) y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F fun y : N ↦ TangentSpace 𝓘(ℝ, F) y] in
theorem back_apply (g : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.mpullback φ φ.contMDiff (SmoothForm.ofFunction (back φ g)) =
      SmoothForm.ofFunction g := by
  ext x v
  rw [SmoothForm.mpullback_apply]
  simp [back]

omit [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [RiemannianBundle fun y : N ↦ TangentSpace 𝓘(ℝ, F) y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F fun y : N ↦ TangentSpace 𝓘(ℝ, F) y] in
theorem pull_smul (g : C^∞⟮I, M; ℝ⟯) (u : SmoothForm J N ℝ 1) :
    pull φ 1 (SmoothForm.funSMulₗ (back φ g) u) = SmoothForm.funSMulₗ g (pull φ 1 u) := by
  rw [←SmoothForm.wedge_ofFunction, ←SmoothForm.wedge_ofFunction, pull_apply,pull_apply,
    SmoothForm.mpullback_wedge (k:=1) (l:=0),back_apply]

theorem pull_pair_smul (g : C^∞⟮I, M; ℝ⟯) (a : W₂) :
    pW (deformationTargetMulRight o' (SmoothForm.ofFunction (back φ g)) a) =
      deformationTargetMulRight o (SmoothForm.ofFunction g) (pW a) := by
  apply Prod.ext
  · simp only [(pullPair_apply φ o o' hg ho _).1, deformationTargetMulRight_apply_fst,
      SmoothForm.mpullback_wedge (k:=0) (l:=0),back_apply]
  · apply Subtype.ext
    simp only [(pullPair_apply φ o o' hg ho _).2, coe_deformationTargetMulRight_apply_snd,
      SmoothForm.mpullback_wedge (k:=2) (l:=0),back_apply]

end ComplexGeometry.SurfaceAnalysis.Adjoint
