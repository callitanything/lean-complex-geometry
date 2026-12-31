module
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! # Extending a smooth map from an open subspace -/

public noncomputable section
open Filter Function TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {𝕜 E F X N : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace N] [ChartedSpace F N]

/-- A smooth map on an open subspace extends to a map smooth at a chosen point. -/
theorem exists_contMDiffAt_open_extension (V : Opens X) (s : V → N)
    (hs : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ s) (x : X) (hx : x ∈ V) :
    ∃ f : X → N, (∀ y : V, f y.val = s y) ∧ ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f x := by
  let f : X → N := Function.extend (Subtype.val : V → X) s (fun _ ↦ s ⟨x,hx⟩)
  have hf (y : V) : f y.val = s y := Subtype.val_injective.extend_apply _ _ y
  refine ⟨f,hf,?_⟩
  apply (contMDiffAt_subtype_iff (f := f) (x := (⟨x,hx⟩ : V))).mp
  exact (hs ⟨x,hx⟩).congr_of_eventuallyEq (Eventually.of_forall hf)
end ComplexGeometry
