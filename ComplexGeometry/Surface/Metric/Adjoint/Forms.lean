module

import ComplexGeometry.Surface.Metric.Adjoint.Sections
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The kernel on one-forms
-/

@[expose] public noncomputable section

open Bundle Function Module TauCeti TauCeti.SeibergWitten
open scoped ContDiff Manifold TensorProduct RealInnerProductSpace TauCeti.Complexification Bundle

namespace ComplexGeometry.SurfaceAnalysis

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "U" => SmoothForm I₀ M ℝ 1
local notation "W" => (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms o)
local notation "F₁" => (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
local notation "V₁" => (fun x : M ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x)
local notation "S" => Cₛ^∞⟮I₀; F₁, V₁⟯
local notation "R₀" => C^∞⟮I₀, M; ℝ⟯
local notation "A₁" => (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) 1)
local notation "A₂" => (deformationTargetSectionEquiv o)

local notation "Q" => (LinearEquiv.toLinearMap A₁ ∘ₗ asdDeformationFormalAdjoint o ∘ₗ LinearEquiv.toLinearMap (LinearEquiv.symm A₂))
local notation "Wₛ" => (DeformationTargetSection o)

omit [ConnectedSpace M]
    [T2Space M]
    [CompactSpace M]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n) fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x] in
theorem one_form_smul (f : R₀) (s : U) :
    A₁ (SmoothForm.funSMulₗ f s) = f • A₁ s := by
  apply (A₁).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  simp

theorem kernel_forms [NeZero n] (hb : finrank ℝ (deRhamCohomology I₀ M 1) = 0)
    (Z : W × W →ₗ[ℝ] U × U)
    (hZ : ∀ (f : R₀) (s : W × W),
      Z (Prod.map (deformationTargetMulRight o (SmoothForm.ofFunction f))
        (deformationTargetMulRight o (SmoothForm.ofFunction f)) s) =
      Prod.map (SmoothForm.funSMulₗ f) (SmoothForm.funSMulₗ f) (Z s)) :
    ∃ u : W × W, u ≠ 0 ∧
      (asdDeformationFormalAdjoint o u.1, asdDeformationFormalAdjoint o u.2) + Z u = 0 := by
  let a := (A₁).prodCongr A₁
  let b := (A₂).prodCongr A₂
  let B := a.toLinearMap ∘ₗ Z ∘ₗ b.symm.toLinearMap
  have hB (f : R₀) : smulCommutator ℝ f B = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨s,rfl⟩ := b.surjective v
    let m := deformationTargetMulRight o (SmoothForm.ofFunction f)
    have hm : f • b s = b (Prod.map m m s) := by
      simp [b,m,LinearEquiv.prodCongr_apply, deformationTargetSectionEquiv_deformationTargetMulRight]
    rw [smulCommutator_apply_apply,hm, LinearMap.zero_apply, sub_eq_zero]
    simp only [B,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
      m,hZ,a,LinearEquiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,one_form_smul]
    rfl
  obtain ⟨t,ht,ht'⟩ := kernel_on_sections o hb ((Q).prodMap (Q) + B)
    (by intro f; rw [map_add,hB,add_zero])
  refine ⟨b.symm t, by simpa using ht, ?_⟩
  apply a.injective
  rw [map_zero, map_add]
  simpa only [B,LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    a,b,LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,LinearMap.prodMap_apply] using ht'

end ComplexGeometry.SurfaceAnalysis
