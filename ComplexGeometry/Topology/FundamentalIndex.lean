module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Index

/-!
# Index of the fundamental group of a covering space

The range of the map from the fundamental group upstairs is the
stabilizer of the chosen point of the fibre. A path-connected covering
space makes the monodromy action transitive.
-/

public section

open Function Set

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
  (hp : IsCoveringMap p) {x : X} {y : Y} (he : p x = y)

theorem injective_fundamentalGroup_map (hp : IsCoveringMap p) (he : p x = y) :
    Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he) := by
  subst y
  intro a b hab
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at hab
  have ht : a.asHom = b.asHom :=
    hp.injective_path_homotopic_map x x (congrArg (fun t : FundamentalGroup Y (p x) ↦ t.asHom) hab)
  cases a
  cases b
  congr

theorem range_fundamentalGroup_map (hp : IsCoveringMap p) (he : p x = y) :
    let _ := hp.fundamentalGroupMulAction y
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range =
      MulAction.stabilizer (FundamentalGroup Y y) (⟨x, he⟩ : p ⁻¹' {y}) := by
  subst y
  let _ := hp.fundamentalGroupMulAction (p x)
  let e : p ⁻¹' {p x} := ⟨x, rfl⟩
  ext γ
  change (∃ g, _ = γ) ↔ hp.monodromy γ.asHom e = e
  constructor
  · rintro ⟨g, rfl⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact hp.monodromy_map g.asHom
  · intro h
    have h₁ : x = (hp.monodromy γ.asHom e).val := congrArg Subtype.val h.symm
    refine ⟨.of ((hp.liftPathQuotient γ.asHom e).cast rfl h₁), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
      IsCoveringMap.map_liftPathQuotient]
    erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]

theorem monodromy_pretransitive [PathConnectedSpace X] (hp : IsCoveringMap p) (y : Y) :
    let _ := hp.fundamentalGroupMulAction y
    MulAction.IsPretransitive (FundamentalGroup Y y) (p ⁻¹' {y}) := by
  let _ := hp.fundamentalGroupMulAction y
  rw [MulAction.isPretransitive_iff]
  intro u v
  let a := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u.val v.val)
  let g : FundamentalGroup Y y :=
    .of ((a.map ⟨p, hp.continuous⟩).cast u.property.symm v.property.symm)
  refine ⟨g, hp.monodromy_eq_of_map_eq (γ := g.asHom) a ?_⟩
  dsimp only [g]
  erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The formula uses the same zero convention for an infinite index and
for an infinite fibre. -/
theorem index_fundamentalGroup_map [PathConnectedSpace X] (hp : IsCoveringMap p) (he : p x = y) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range.index =
      Nat.card {z : X // p z = y} := by
  let _ := hp.fundamentalGroupMulAction y
  have := monodromy_pretransitive hp y
  rw [range_fundamentalGroup_map hp he]
  exact MulAction.index_stabilizer_of_transitive _ _

/-- The subgroup associated to a connected covering space has index the
cardinality of the chosen fibre, with no regularity assumption. -/
theorem exists_subgroup_of_covering [PathConnectedSpace X] (hp : IsCoveringMap p)
    (he : p x = y) :
    ∃ H : Subgroup (FundamentalGroup Y y), H.index = Nat.card {z : X // p z = y} ∧
      Nonempty (H ≃* FundamentalGroup X x) :=
  ⟨_, index_fundamentalGroup_map hp he,
    ⟨(MonoidHom.ofInjective (injective_fundamentalGroup_map hp he)).symm⟩⟩

theorem exists_finiteIndex_subgroup_of_covering [PathConnectedSpace X] (hp : IsCoveringMap p)
    (he : p x = y) (hf : Finite {z : X // p z = y}) :
    ∃ H : Subgroup (FundamentalGroup Y y), H.FiniteIndex ∧
      Nonempty (H ≃* FundamentalGroup X x) := by
  obtain ⟨H, hi, h⟩ := exists_subgroup_of_covering hp he
  have : Nonempty {z : X // p z = y} := ⟨⟨x, he⟩⟩
  exact ⟨H, Subgroup.finiteIndex_iff.mpr (hi.trans_ne Nat.card_pos.ne'), h⟩

end ComplexGeometry
