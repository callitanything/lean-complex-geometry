module

import ComplexGeometry.Surface.Period.Potential.SmoothExtension
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.Surface.Period.Potential.RealDC

/-!
# The local formula for the defect
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)

omit [FiniteDimensional ℂ E] in
theorem smooth_decomposition {f : M → ℂ} (hf : ContMDiff J C ∞ f) :
    ∃ η : SmoothForm J M ℝ 1,
      (∀ y : M, ∀ v : E, η.val y ![v] = defect E f y v) ∧
      mextDeriv η.val = (-2 : ℝ) • ddbarForm E (imCLM ∘ f) := by
  have hi := imCLM.contDiff.comp_contMDiff hf
  have hr := reCLM.contDiff.comp_contMDiff hf
  obtain ⟨τ,hτ,he⟩ := exists_real_dC hi
  let ξ : SmoothForm J M ℝ 0 := SmoothForm.ofFunction ⟨_,hr⟩
  refine ⟨-τ - mextDerivₗ J 0 ξ,?_,?_⟩
  · intro y v
    change -τ.val y ![v] - (mextDerivₗ J 0 ξ).val y ![v] = _
    rw [hτ,_root_.neg_neg,mextDerivₗ_apply]
    unfold ξ
    rw [SmoothForm.coe_ofFunction,mextDeriv_ofFunction_apply]
    have hp : f = pair (reCLM ∘ f) (imCLM ∘ f) := by
      funext y
      exact (Complex.eta (f y)).symm
    exact (defect_pair (hr y) (hi y) v).symm.trans (congrArg (fun g ↦ defect E g y v) hp.symm)
  · rw [← mextDerivₗ_apply, map_sub, map_neg]
    have hz : mextDerivₗ J 1 (mextDerivₗ J 0 ξ) = 0 := by
      change (mextDerivₗ J 1 ∘ₗ mextDerivₗ J 0) ξ = _
      rw [mextDerivₗ_comp_mextDerivₗ,LinearMap.zero_apply]
    rw [hz, sub_zero, neg_smul]
    change -(mextDerivₗ J 1 τ).val = _
    rw [mextDerivₗ_apply,he]

theorem defect_local [T2Space M] {x : M} {f : M → ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt J C ∞ f y) :
    ∃ η : SmoothForm J M ℝ 1,
      ∀ᶠ y in 𝓝 x, (∀ v : E, η.val y ![v] = defect E f y v) ∧
        mextDeriv η.val y = (-2 : ℝ) • ddbarForm E (imCLM ∘ f) y := by
  obtain ⟨g,hg,he⟩ := extend_germ hf
  obtain ⟨η,hη,hd⟩ := smooth_decomposition hg
  refine ⟨η,?_⟩
  filter_upwards [he.eventuallyEq_nhds] with y hy
  constructor
  · intro v
    rw [hη]
    unfold defect
    rw [hy.mfderiv_eq]
    rfl
  · rw [hd,Pi.smul_apply, ddbarForm_congr_of_eventuallyEq (hy.fun_comp imCLM)]

end ComplexGeometry.SurfaceAnalysis.Potentials
