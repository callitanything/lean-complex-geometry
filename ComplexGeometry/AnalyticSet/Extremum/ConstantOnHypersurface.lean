module

import ComplexGeometry.Sheaf.Function.HolomorphicRestriction
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# Locally extendible functions on a compact connected hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {Z : Set X} [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem IsAnalyticHypersurface.eq_of_local_extension
    (hZ : IsAnalyticHypersurface E Z) (hk : IsCompact Z) (hc : IsConnected Z)
    (g : X → ℂ) (h : ∀ x ∈ Z, ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Z → g y = f y) {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) :
    g x = g y := by
  let := isCompact_iff_compactSpace.mp hk
  let := isConnected_iff_connectedSpace.mp hc
  let U := fun _ : Unit ↦ (⊤ : Opens ↥Z)
  let v := fun i (z : U i) ↦ g z.val.val
  have he (i : Unit) : IsHolomorphicRestriction E (v i) := by
    intro z
    obtain ⟨f,hf,he⟩ := h z.val z.val.property
    refine ⟨f,hf,?_⟩
    have ht : Tendsto (fun w : U i ↦ w.val.val) (𝓝 z) (𝓝 z.val.val) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.tendsto
    filter_upwards [ht.eventually he] with w hw
    exact hw w.val.property
  have hl := isLocallyConstant_of_im_eq (U := U) (g := v)
    (fun z ↦ ⟨(),mem_univ _⟩) (fun i ↦ (he i).continuous)
    (fun i ↦ hZ.constantAtImaginaryMin (he i)) (fun _ _ _ _ _ ↦ rfl) ()
  let : PreconnectedSpace (U ()) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_univ (α := ↥Z))
  exact hl.apply_eq_of_preconnectedSpace ⟨⟨x,hx⟩,mem_univ _⟩ ⟨⟨y,hy⟩,mem_univ _⟩

end ComplexGeometry
