module

import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic lifts on a simply connected domain
-/

public section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {π : Y → Z} {p : X → Z}

theorem existsUnique_localDiffeomorph_lift (hc : IsCoveringMap π)
    (hπ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π)
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p)
    {x : X} {y : Y} (he : π y = p x) :
    ∃! f : X → Y, IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f ∧ f x = y ∧ π ∘ f = p := by
  obtain ⟨f, ⟨hf, hf'⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    ⟨p, hp.contMDiff.continuous⟩ x y he
  exact ⟨f, ⟨isLocalDiffeomorph_of_lift hπ hp f.continuous hf', hf, hf'⟩,
    fun g hg ↦ hc.eq_of_comp_eq hg.1.contMDiff.continuous f.continuous
      (hg.2.2.trans hf'.symm) x (hg.2.1.trans hf.symm)⟩

theorem exists_localDiffeomorph_lift (hc : IsCoveringMap π) (hs : Surjective π)
    (hπ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π)
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p) :
    ∃ f : X → Y, IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f ∧ π ∘ f = p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, he⟩ := hs (p x)
  obtain ⟨f, ⟨hf, _, hf'⟩, _⟩ := existsUnique_localDiffeomorph_lift hc hπ hp he
  exact ⟨f, hf, hf'⟩

end ComplexGeometry
