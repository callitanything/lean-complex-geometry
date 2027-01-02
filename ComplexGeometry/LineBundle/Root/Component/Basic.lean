module

import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Manifold.Open.OpenRestriction
import ComplexGeometry.Topology.Covering.Homology.ComponentHomology
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Topology.Covering.Components.CoveringComponent
public import ComplexGeometry.Topology.Homology.Singular.SingularMap

/-!
# A component of the space of roots of a line bundle

Even when the space of roots is disconnected, each component is a
quotient covering for its stabilizer. Compute its monodromy on first homology.
-/

@[expose] public noncomputable section

open Function MulAction Set TopologicalSpace
open scoped Manifold ContDiff Pointwise Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : L.Root s hn hs)

/-- The open connected component containing the specified root. -/
def component : Opens (L.Root s hn hs) :=
  letI := ChartedSpace.locallyConnectedSpace E (L.Root s hn hs)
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

variable [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem isLocalDiffeomorph_componentBase :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (componentBase a) := by
  exact isLocalDiffeomorph_comp isLocalDiffeomorph_base (isLocalDiffeomorph_subtypeVal (component a))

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
  let := ChartedSpace.locallyConnectedSpace E (L.Root s hn hs)
  let : NeZero n := ⟨hn.ne'⟩
  exact componentProjection_isCoveringMap base_smul (fun x y h ↦ existsUnique_smul h)
    isCoveringMap_base a

theorem isQuotientCoveringMap_componentBase :
    IsQuotientCoveringMap (componentBase a) (componentGroup a) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let := ChartedSpace.locallyConnectedSpace E (L.Root s hn hs)
  let : NeZero n := ⟨hn.ne'⟩
  exact componentProjection_isQuotientCoveringMap base_smul (fun x y h ↦ existsUnique_smul h)
    isCoveringMap_base a

theorem exists_component_monodromy :
    ∃ χ : Multiplicative (FirstHomology M) →* componentGroup a,
      Surjective χ ∧ χ.ker = AddSubgroup.toSubgroup
        (FirstHomology.map ⟨componentBase a, (isCoveringMap_componentBase a).continuous⟩).range := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let := ChartedSpace.locallyPathConnectedSpace E (L.Root s hn hs)
  let : NeZero n := ⟨hn.ne'⟩
  exact exists_component_firstHomology_monodromy base_smul (fun x y h ↦ existsUnique_smul h)
    isCoveringMap_base a

end ComplexGeometry.LineCocycle.Root
