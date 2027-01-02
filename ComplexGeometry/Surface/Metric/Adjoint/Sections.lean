module

import ComplexGeometry.Surface.Metric.Adjoint.Composition
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
import ComplexGeometry.Manifold.DifferentialOperator.Index.Composition
import ComplexGeometry.Manifold.DifferentialOperator.Index.Pairs

/-!
# The kernel on sections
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

theorem kernel_on_sections [NeZero n] (hb : finrank ℝ (deRhamCohomology I₀ M 1) = 0)
    (P : Wₛ × Wₛ →ₗ[ℝ] S × S)
    (h : ∀ f : R₀, smulCommutator ℝ f P = smulCommutator ℝ f ((Q).prodMap (Q))) :
    ∃ w, w ≠ 0 ∧ P w = 0 := by
  let D := deformationOperatorSection o (asdDeformationOperator o)
  obtain ⟨hi,hs⟩ := defect_deformation o hb
  have hd (s : S) : D s = A₂ (asdDeformationOperator o ((A₁).symm s)) := by
    simp [D]
  apply kernel_from_composite D P
  · intro x y hxy
    rw [hd,hd] at hxy
    exact (A₁).symm.injective (hi ((A₂).injective hxy))
  · intro hd'
    apply hs
    intro w
    obtain ⟨s,hs'⟩ := hd' (A₂ w)
    rw [hd] at hs'
    exact ⟨(A₁).symm s,(A₂).injective hs'⟩
  · have hD := deformationOperatorSection_mem_differentialOperators_one
      (hasAsdDeformationCommutator_asdDeformationOperator o)
    have hh := comm_comp_pair D (Q) P hD h
    unfold D at hh
    simp only [laplace_composite] at hh
    let : Nontrivial F₁ :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=CoordinateSpace n) (F:=ℝ)
        (0 : Fin 1)).symm.toEquiv.nontrivial
    exact laplace_pairs _ _ (smulCommutator_smulCommutator_hodgeLaplacianSection_apply
      o (show 1 + 3 = 2 + 2 from rfl)) hh

end ComplexGeometry.SurfaceAnalysis
