module

import ComplexGeometry.Surface.Classification.Table.EulerRecognition
import ComplexGeometry.Surface.Cover.EnriquesEuler
import ComplexGeometry.Surface.Classification.CanonicalComponent
import ComplexGeometry.Surface.MinimalModel.Torsion
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.Surface.Classification.Table.Membership

/-!
# Recognition of K3 surfaces on the components of an Enriques root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CanonicalRoot

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- Each component is a double cover even when the original root
has degree greater than two. -/
theorem card_fiber_enriques (h : IsEnriquesSurface E X) (x : X) :
    Nat.card {y : component a // componentBase a y = x} = 2 :=
  (a.card_fiber_componentBase x).trans (a.card_componentGroup_eq_canonicalOrder.trans h.2.2)

/-- Only classification of the component is used. No value of either
Euler characteristic is required. -/
theorem k3_component_of_classes (h : IsEnriquesSurface E X)
    (hrows : ∀ M : MinimalModel E (component a), ∃ c, M.HasClass c) :
    IsK3Surface E (component a) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
  have hp : 0 < canonicalOrder E (component a) := by rw [a.canonicalOrder_component]; decide
  let M := MinimalModel.of_minimal (isMinimalSurface_of_canonicalOrder_pos h.1.dimension hp)
  obtain ⟨c,hc⟩ := hrows M
  have hle : 4 ≤ eulerChar (component a) := a.four_le_eulerChar_component h
  exact (M.k3_iff_of_hasClass hc).mpr ⟨a.canonicalOrder_component,
    show eulerChar (component a) ≠ 0 by omega⟩

end ComplexGeometry.CanonicalRoot
