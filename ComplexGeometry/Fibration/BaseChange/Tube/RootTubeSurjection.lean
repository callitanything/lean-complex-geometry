module

import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeHomeomorph
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Surjectivity of a lifted map on a nonzero fiber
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
  (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ) ∞ B] in
include hu in
theorem RootPresentation.surjective_on_tubeFiber {T : Type*} {f : fiberTube hp.continuous U → T}
    {z : ℂ} (hz : z ≠ 0) (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity)
    (hs : Surjective (f ∘ fiberToTube hp a)) :
    Surjective (fun r : D.parameter ⁻¹' {z} ↦ f (D.projection r.val)) := by
  obtain ⟨e, he⟩ := D.exists_tubeFiberHomeomorph hp hu hz a ha
  intro y
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨r, hr⟩ := e.surjective x
  refine ⟨r, ?_⟩
  have hproj : D.projection r.val = fiberToTube hp a x := by
    apply Subtype.ext
    exact (he r).symm.trans (congrArg Subtype.val hr)
  change f (D.projection r.val) = y
  rw [hproj]
  exact hx

end ComplexGeometry
