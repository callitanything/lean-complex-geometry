module

public import ComplexGeometry.Manifold.DifferentialOperator.Index.Pairs
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential

/-!
# The composite of a perturbed adjoint with the deformation operator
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

theorem defect_deformation (hb : finrank ℝ (deRhamCohomology I₀ M 1) = 0) :
    Injective (asdDeformationOperator o) ∧ ¬ Surjective (asdDeformationOperator o) := by
  constructor
  · have : FiniteDimensional ℝ (LinearMap.ker (asdDeformationOperator o)) := by
      rw [ker_asdDeformationOperator_eq_harmonicForms]
      exact finiteDimensional_harmonicForms _ _
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    rw [finrank_ker_asdDeformationOperator,hb]
  · intro hs
    have h := LinearMap.index_of_surjective hs
    rw [index_asdDeformationOperator,finrank_deRhamCohomology_zero, hb] at h
    omega

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
theorem laplace_composite :
    ((A₁).toLinearMap ∘ₗ asdDeformationFormalAdjoint o ∘ₗ (A₂).symm.toLinearMap) ∘ₗ
      deformationOperatorSection o (asdDeformationOperator o) =
        hodgeLaplacianSection o (show 1 + 3 = 2 + 2 from rfl) := by
  apply LinearMap.ext
  intro s
  have h := LinearMap.congr_fun (asdDeformationFormalAdjoint_comp_asdDeformationOperator o)
    (SmoothBundleForm.ofContMDiffSection s)
  apply (A₁).symm.injective
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap, deformationOperatorSection_apply,
    LinearEquiv.symm_apply_apply]
  simpa using h

end ComplexGeometry.SurfaceAnalysis
