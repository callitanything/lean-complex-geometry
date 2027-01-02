module

import ComplexGeometry.AnalyticSet.Component.IrreducibleOpen
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# Irreducibility of a fiber in the open tube
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} {U : Opens B} (b : U)

theorem IsIrreducibleAnalyticSubset.tubeProjection (hp : Continuous p)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    IsIrreducibleAnalyticSubset E (ComplexGeometry.tubeProjection hp U ⁻¹' {b}) := by
  have hbsub : p ⁻¹' {b.val} ⊆ fiberTube hp U := by
    intro x hx
    change p x ∈ U
    have he : p x = b.val := hx
    rw [he]
    exact b.property
  have hh := hi.onOpen hbsub
  convert hh using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun he ↦ congrArg Subtype.val he, fun he ↦ Subtype.ext he⟩

end ComplexGeometry
