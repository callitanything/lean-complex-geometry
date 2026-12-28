module

public import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibres
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Components of a covering with a group acting simply transitively on each fibre

On a chosen component the relevant group is its setwise stabilizer.
It need not be the group acting on the total space.
-/

public section

open Set Function MulAction TopologicalSpace
open scoped Pointwise

namespace ComplexGeometry

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

/-- A component viewed as an open subset, with the inherited charts when present. -/
abbrev componentOpen [LocallyConnectedSpace X] (a : X) : Opens X :=
  ⟨connectedComponent a, isOpen_connectedComponent⟩

theorem componentProjection_surjective [PathConnectedSpace Y]
    (hp : IsCoveringMap p) (a : X) : Surjective (fun x : connectedComponent a ↦ p x) := by
  intro y
  obtain ⟨x, hx⟩ := hp.comp_subtypeVal_pathComponent_surjective a y
  exact ⟨⟨x, pathComponent_subset_component a x.property⟩, hx⟩

variable [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- An element taking one point of the component back into it preserves the component. -/
theorem mem_componentStabilizer_iff {a : X} (x : connectedComponent a) (g : G) :
    g ∈ stabilizer G (connectedComponent a) ↔ g • (x : X) ∈ connectedComponent a := by
  constructor
  · intro hg
    have h := Set.smul_mem_smul_set (a := g) x.property
    rwa [mem_stabilizer_iff.mp hg] at h
  · intro hx
    rw [mem_stabilizer_iff]
    have hcomp : connectedComponent (g • (x : X)) = connectedComponent a :=
      (connectedComponent_eq hx).symm
    have hxcomp : connectedComponent (x : X) = connectedComponent a :=
      (connectedComponent_eq x.property).symm
    have hsub : g • connectedComponent a ⊆ connectedComponent a := by
      change (fun z : X ↦ g • z) '' connectedComponent a ⊆ connectedComponent a
      simpa only [hxcomp, hcomp] using
        (continuous_const_smul g).image_connectedComponent_subset (x : X)
    apply Set.Subset.antisymm hsub
    intro z hz
    have hz' : g⁻¹ • z ∈ connectedComponent (g⁻¹ • (g • (x : X))) := by
      apply (continuous_const_smul g⁻¹).mapsTo_connectedComponent (g • (x : X))
      rw [hcomp]
      exact hz
    have hz'' : g⁻¹ • z ∈ connectedComponent a := by simpa [hxcomp] using hz'
    exact ⟨g⁻¹ • z, hz'', by simp⟩

theorem continuous_stabilizer_smul {s : Set X} (g : stabilizer G s) :
    Continuous (fun x : s ↦ g • x) := by
  apply Continuous.subtype_mk
  exact (continuous_const_smul (g : G)).comp continuous_subtypeVal

variable (hover : ∀ (g : G) x, p (g • x) = p x)
  (htrans : ∀ x y, p x = p y → ∃! g : G, g • x = y)

omit [TopologicalSpace Y] in
include htrans in
theorem existsUnique_stabilizer_smul {a : X} (x y : connectedComponent a)
    (he : p x = p y) : ∃! g : stabilizer G (connectedComponent a), g • x = y := by
  obtain ⟨g, hg, huniq⟩ := htrans x y he
  have hmem : g ∈ stabilizer G (connectedComponent a) :=
    (mem_componentStabilizer_iff x g).2 (hg ▸ y.property)
  refine ⟨⟨g, hmem⟩, ?_, ?_⟩
  · exact Subtype.ext hg
  · intro k hk
    apply Subtype.ext
    exact huniq k (congrArg Subtype.val hk)

include hover htrans in
theorem componentProjection_card_fibre [PathConnectedSpace Y]
    (hp : IsCoveringMap p) (a : X) (y : Y) :
    Nat.card {x : connectedComponent a // p x = y} =
      Nat.card (stabilizer G (connectedComponent a)) := by
  classical
  obtain ⟨x, hx⟩ := componentProjection_surjective hp a y
  let f : stabilizer G (connectedComponent a) → {z : connectedComponent a // p z = y} :=
    fun g ↦ ⟨g • x, by simpa [hx] using hover (g : G) x⟩
  have hf : Bijective f := by
    constructor
    · intro g h he
      have he' : g • x = h • x := congrArg Subtype.val he
      obtain ⟨k, hk, hu⟩ := existsUnique_stabilizer_smul htrans x (g • x)
        (by simpa using (hover (g : G) x).symm)
      exact (hu g rfl).trans (hu h he'.symm).symm
    · intro z
      obtain ⟨g, hg, _⟩ := existsUnique_stabilizer_smul htrans x z.val (hx.trans z.property.symm)
      exact ⟨g, Subtype.ext hg⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

include hover htrans in
theorem componentProjection_isCoveringMap [Finite G] [LocallyConnectedSpace X]
    [T2Space X] [PathConnectedSpace Y] (hp : IsCoveringMap p) (a : X) :
    IsCoveringMap (fun x : connectedComponent a ↦ p x) := by
  have hloc : IsLocalHomeomorph (fun x : connectedComponent a ↦ p x) :=
    hp.isLocalHomeomorph.comp (isOpen_connectedComponent.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  have hpos : 0 < Nat.card (stabilizer G (connectedComponent a)) := Nat.card_pos
  exact isCoveringMap_of_constant_card hloc hpos (componentProjection_card_fibre hover htrans hp a)

end ComplexGeometry
