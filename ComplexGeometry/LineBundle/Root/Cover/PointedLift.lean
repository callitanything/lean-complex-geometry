module

import ComplexGeometry.LineBundle.Root.TrivializingLift
import ComplexGeometry.Topology.Map.Components.PointedComponent
public import ComplexGeometry.LineBundle.Root.Component.Basic
import ComplexGeometry.LineBundle.Root.Component.Order
import ComplexGeometry.LineBundle.Root.Lift
import ComplexGeometry.LineBundle.Root.RootCover

/-!
# The pointed lifting property of a root component
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] (a : L.Root s hn hs)

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [CompactSpace X] [ConnectedSpace X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

omit [ConnectedSpace M] in
/-- The criterion holds for any point in any component over the base point. -/
theorem existsUnique_componentLift_iff (x : X) (y : component a)
    (h : componentBase a y = f x) :
    (∃! u : X → component a, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ u ∧
      componentBase a ∘ u = f ∧ u x = y) ↔ (L.pullback hf).IsTrivial := by
  constructor
  · rintro ⟨u, ⟨hu, he, _⟩, _⟩
    apply (exists_continuous_lift_iff hf s hn hs).mp
    exact ⟨Subtype.val ∘ u, continuous_subtypeVal.comp hu.continuous, he⟩
  · intro ht
    have hl := (exists_continuous_lift_iff hf s hn hs).mpr ht
    obtain ⟨u, ⟨hu, he, hux⟩, huniq⟩ := existsUnique_lift_to_component
      isCoveringMap_base base_smul (fun _ _ h ↦ (existsUnique_smul h).exists) hl a x y h
    refine ⟨u, ⟨contMDiff_of_continuous_lift (isLocalDiffeomorph_componentBase a) hf hu he, he, hux⟩, ?_⟩
    intro v hv
    exact huniq v ⟨hv.1.continuous, hv.2⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The component itself trivializes the line, with no compactness assumption. -/
theorem isTrivial_pullback_componentBase :
    (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).IsTrivial := by
  exact ⟨componentFrame a, fun x ↦ value_ne_zero x.val⟩

end ComplexGeometry.LineCocycle.Root
