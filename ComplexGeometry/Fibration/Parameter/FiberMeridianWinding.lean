module

import ComplexGeometry.LineBundle.Root.Presentation.Winding
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Topology.Winding.Period

/-!
# Winding of a projected fiber meridian in a parameter vanishing only at the center
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  (hp : Continuous p)
  (b : B) {V : Opens B}
  (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (t : C(B, ℂ)) (ht : ∀ y, t y = 0 ↔ y = b)
  (D : RootPresentation E (t ∘ p))

set_option backward.isDefEq.respectTransparency false in
include hv ht in
theorem RootPresentation.winding_fiberMeridian (hr : D.IsReduced) {u : FirstHomology (fiberTube hp V)}
    (hu : u ∈ componentMeridians E (p ⁻¹' {b}) (fiberTube hp V) (p ⁻¹' {b})) :
    Winding.periods (t.comp (ContinuousMap.subtypeVal (V : Set B)))
        (fun y h ↦ (hv y.val).mp y.property ((ht y.val).mp h))
        (FirstHomology.map ((⟨p, hp⟩ : C(M, B)).restrictPreimage V) u) =
      (D.multiplicity : ℤ) := by
  rw [Winding.periods_map]
  have hzero : (t ∘ p) ⁻¹' {0} = p ⁻¹' {b} := by
    ext y
    exact ht (p y)
  apply D.winding_meridian (V := fiberTube hp V) (S := p ⁻¹' {b}) _ _ (fun _ ↦ rfl) hr
  simpa only [hzero] using hu

end ComplexGeometry
