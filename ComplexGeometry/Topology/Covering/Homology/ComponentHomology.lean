module

import ComplexGeometry.Topology.Covering.Components.CoveringComponent
import ComplexGeometry.Topology.Covering.Homology.HomologyCover
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Quotient

/-!
# First homology and the stabilizer of a component of a finite cover

Work on a connected component even if the original space of the cover
is disconnected. A simply transitive action on each fiber restricts to
a quotient covering for the stabilizer.
-/

public section

open Function Set MulAction
open scoped Pointwise

namespace ComplexGeometry

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [LocallyConnectedSpace X] [PathConnectedSpace Y]
  [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X] {p : X → Y}

theorem componentProjection_isQuotientCoveringMap
    (hover : ∀ (g : G) x, p (g • x) = p x)
    (htrans : ∀ x y, p x = p y → ∃! g : G, g • x = y)
    (hp : IsCoveringMap p) (a : X) :
    IsQuotientCoveringMap (fun x : connectedComponent a ↦ p x)
      (stabilizer G (connectedComponent a)) := by
  have hc : ContinuousConstSMul (stabilizer G (connectedComponent a)) (connectedComponent a) :=
    ⟨continuous_stabilizer_smul⟩
  have hfree : IsCancelSMul (stabilizer G (connectedComponent a)) (connectedComponent a) := by
    constructor
    intro g h x he
    apply Subtype.ext
    have he' : (g : G) • (x : X) = (h : G) • (x : X) := congrArg Subtype.val he
    obtain ⟨k, hk, hu⟩ := htrans x ((g : G) • (x : X)) (hover g x).symm
    exact (hu g rfl).trans (hu h he'.symm).symm
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨componentProjection_isCoveringMap hover htrans hp a,
    componentProjection_surjective hp a, hc, hfree, ?_⟩
  intro x y
  rw [MulAction.mem_orbit_iff]
  constructor
  · intro he
    exact (existsUnique_stabilizer_smul htrans y x he.symm).exists
  · rintro ⟨g, rfl⟩
    exact hover g y

universe u

section

variable {X Y : Type u} {G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [LocallyPathConnectedSpace X] [PathConnectedSpace Y]
  [CommGroup G] [Finite G] [MulAction G X] [ContinuousConstSMul G X] {p : X → Y}

theorem exists_component_firstHomology_monodromy
    (hover : ∀ (g : G) x, p (g • x) = p x)
    (htrans : ∀ x y, p x = p y → ∃! g : G, g • x = y)
    (hp : IsCoveringMap p) (a : X) :
    ∃ χ : Multiplicative (FirstHomology Y) →* stabilizer G (connectedComponent a),
      Surjective χ ∧ χ.ker = AddSubgroup.toSubgroup
        (FirstHomology.map ⟨fun x : connectedComponent a ↦ p x,
          hp.continuous.comp continuous_subtypeVal⟩).range := by
  let : LocallyPathConnectedSpace (connectedComponent a) := isOpen_connectedComponent.locallyPathConnectedSpace
  let : ConnectedSpace (connectedComponent a) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace (connectedComponent a) := PathConnectedSpace.of_locallyPathConnectedSpace
  exact exists_firstHomology_monodromy (componentProjection_isQuotientCoveringMap hover htrans hp a)

end

end ComplexGeometry
