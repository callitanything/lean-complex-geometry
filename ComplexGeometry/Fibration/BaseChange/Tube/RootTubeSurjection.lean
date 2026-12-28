module

public import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeHomeomorph
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Surjectivity of a lifted map on a nonzero fibre
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X]
  {U : Opens B} {b : B} (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
  (D : RootPresentation E (fun x : fibreTube hp.continuous U ↦ curveParameter b (p x.val)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ) ∞ B] in
include hu in
theorem RootPresentation.surjective_on_tubeFibre {T : Type*} {f : fibreTube hp.continuous U → T}
    {z : ℂ} (hz : z ≠ 0) (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity)
    (hs : Surjective (f ∘ fibreToTube hp a)) :
    Surjective (fun r : D.parameter ⁻¹' {z} ↦ f (D.projection r.val)) := by
  obtain ⟨e, he⟩ := D.exists_tubeFibreHomeomorph hp hu hz a ha
  intro y
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨r, hr⟩ := e.surjective x
  refine ⟨r, ?_⟩
  have hproj : D.projection r.val = fibreToTube hp a x := by
    apply Subtype.ext
    exact (he r).symm.trans (congrArg Subtype.val hr)
  change f (D.projection r.val) = y
  rw [hproj]
  exact hx

end ComplexGeometry
