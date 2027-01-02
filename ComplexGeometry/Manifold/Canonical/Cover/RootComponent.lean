module

import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Topology.Covering.Components.CoveringComponent
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Topology.Covering.Deck.DeckAction
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# A chosen component of a canonical root cover

The order of the stabilizer of the component is the degree of its projection.
The base may be noncompact and the chosen exponent need not be minimal.
-/

@[expose] public noncomputable section

open Function MulAction Set TopologicalSpace
open scoped Manifold ContDiff Pointwise

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The open connected component containing the specified root. -/
def component : Opens (CanonicalRoot s hn hs) :=
  letI := ChartedSpace.locallyConnectedSpace E (CanonicalRoot s hn hs)
  componentOpen a

/-- The setwise stabilizer, as a concrete subgroup of the roots of unity. -/
def componentGroup : Subgroup (rootsOfUnity n ℂ) :=
  stabilizer (rootsOfUnity n ℂ) (connectedComponent a)

/-- Projection of the chosen component. -/
def componentBase (x : component a) : M := x.val.base

/-- The character is the inclusion of the actual stabilizer in the units. -/
def componentCharacter : componentGroup a →* ℂˣ :=
  (rootsOfUnity n ℂ).subtype.comp (componentGroup a).subtype

instance instComponentMulAction : MulAction (componentGroup a) (component a) :=
  inferInstanceAs (MulAction (stabilizer (rootsOfUnity n ℂ) (connectedComponent a))
    (connectedComponent a))

instance instConnectedSpaceComponent : ConnectedSpace (component a) := by
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

instance instContinuousConstSMulComponent :
    ContinuousConstSMul (componentGroup a) (component a) := by
  exact ⟨fun g ↦ continuous_stabilizer_smul g⟩

instance instFiniteComponentGroup : Finite (componentGroup a) := by
  let : NeZero n := ⟨hn.ne'⟩
  infer_instance

instance instIsCyclicComponentGroup : IsCyclic (componentGroup a) := by
  let : NeZero n := ⟨hn.ne'⟩
  infer_instance

@[simp]
theorem val_component_smul (g : componentGroup a) (x : component a) :
    (g • x).val = g.val • x.val := by
  rfl

@[simp]
theorem componentBase_smul (g : componentGroup a) (x : component a) :
    componentBase a (g • x) = componentBase a x := by
  exact base_smul g.val x.val

theorem componentCharacter_injective : Injective (componentCharacter a) := by
  exact Subtype.val_injective.comp Subtype.val_injective

theorem card_componentGroup_dvd : Nat.card (componentGroup a) ∣ n := by
  let : NeZero n := ⟨hn.ne'⟩
  exact (componentGroup a).card_subgroup_dvd_card.trans (Complex.card_rootsOfUnity n).dvd

theorem existsUnique_component_smul (x y : component a)
    (h : componentBase a x = componentBase a y) : ∃! g : componentGroup a, g • x = y := by
  exact existsUnique_stabilizer_smul (fun x y h ↦ existsUnique_smul h) x y h

theorem isLocalDiffeomorph_componentBase :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (componentBase a) := by
  exact isLocalDiffeomorph_comp isLocalDiffeomorph_base (isLocalDiffeomorph_subtypeVal (component a))

theorem isLocalDiffeomorph_component_smul (g : componentGroup a) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : component a ↦ g • x) := by
  apply isLocalDiffeomorph_of_lift (isLocalDiffeomorph_subtypeVal (component a))
    (isLocalDiffeomorph_comp (isLocalDiffeomorph_smul g.val)
      (isLocalDiffeomorph_subtypeVal (component a)))
  · exact continuous_stabilizer_smul g
  · rfl

variable [T2Space M] [ConnectedSpace M]

theorem surjective_componentBase : Surjective (componentBase a) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  exact componentProjection_surjective isCoveringMap_base a

theorem card_fiber_componentBase (y : M) :
    Nat.card {x : component a // componentBase a x = y} = Nat.card (componentGroup a) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  exact componentProjection_card_fiber base_smul (fun x y h ↦ existsUnique_smul h)
    isCoveringMap_base a y

theorem isCoveringMap_componentBase : IsCoveringMap (componentBase a) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let := ChartedSpace.locallyConnectedSpace E (CanonicalRoot s hn hs)
  let : NeZero n := ⟨hn.ne'⟩
  exact componentProjection_isCoveringMap base_smul (fun x y h ↦ existsUnique_smul h)
    isCoveringMap_base a

/-- The setwise stabilizer accounts for every deck transformation of the component. -/
def componentDeckEquiv : componentGroup a ≃* deck (componentBase a) :=
  MulEquiv.ofBijective (toDeck (componentBase_smul a))
    (bijective_toDeck (isCoveringMap_componentBase a) (componentBase_smul a)
      (existsUnique_component_smul a))

end ComplexGeometry.CanonicalRoot
