module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology

/-!
# Surjectivity on a subset mapping onto a fibre inside a tube
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem surjOn_of_image_tubeFibre {N Y : Type*} {X B : Type} [TopologicalSpace X]
    [TopologicalSpace B] (p : C(X, B)) {U : Opens B} (b : U)
    {f : ↥(fibreTube p.continuous U) → Y} (hf : Surjective (f ∘ inclusionInTube p b))
    {π : N → ↥(fibreTube p.continuous U)} {S : Set N}
    (h : π '' S = tubeProjection p.continuous U ⁻¹' {b}) :
    SurjOn (f ∘ π) S univ := by
  intro y _
  obtain ⟨x, hx⟩ := hf y
  have hmem : inclusionInTube p b x ∈ tubeProjection p.continuous U ⁻¹' {b} := by
    change tubeProjection p.continuous U (inclusionInTube p b x) = b
    apply Subtype.ext
    exact x.property
  rw [← h] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  refine ⟨z, hz, ?_⟩
  change f (π z) = y
  rw [he]
  exact hx

end ComplexGeometry
