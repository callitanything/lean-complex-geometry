module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import ComplexGeometry.Topology.FiberBundle.Transport.Monodromy
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex

/-!
# The image on first homology of a connected covering space

Its index divides the number of sheets. For a quotient by an abelian group
the quotient on homology is precisely the group acting on the cover.
-/

public section

open Function

namespace ComplexGeometry

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] {x : X} {y : Y} {p : X → Y}

theorem range_firstHomology_map (f : C(X, Y)) (h : f x = y) :
    AddSubgroup.toSubgroup (FirstHomology.map f).range =
      (FundamentalGroup.mapOfEq f h).range.map (hurewicz y) := by
  ext b
  change (∃ a, FirstHomology.map f a = b.toAdd) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := (isAbelianization_hurewicz x).surjective (Multiplicative.ofAdd a)
    refine ⟨_, ⟨g, rfl⟩, Multiplicative.toAdd.injective ?_⟩
    rw [← hurewicz_mapOfEq, hg]
    exact ha
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, hurewicz_mapOfEq x f h g⟩

theorem index_firstHomology_map_dvd (hp : IsCoveringMap p)
    (hs : Surjective p) (y : Y) :
    (FirstHomology.map ⟨p, hp.continuous⟩).range.index ∣ Nat.card {z : X // p z = y} := by
  obtain ⟨x, hx⟩ := hs y
  have := hs.pathConnectedSpace hp.continuous
  rw [← AddSubgroup.index_toSubgroup, range_firstHomology_map _ hx,
    ← index_fundamentalGroup_map hp hx]
  exact Subgroup.index_map_dvd _ (isAbelianization_hurewicz y).surjective

/-- The first homology of the base modulo the image from the covering
space is an abelianization of the covering group. -/
theorem exists_firstHomology_quotient {G B : Type*} [Group G] [Group B] [MulAction G X]
    (hp : IsQuotientCoveringMap p G) {q : G →* B} (hq : Group.IsAbelianization q) :
    ∃ χ : Multiplicative (FirstHomology Y) →* B, Surjective χ ∧
      χ.ker = AddSubgroup.toSubgroup (FirstHomology.map ⟨p, hp.continuous⟩).range := by
  have := hp.surjective.pathConnectedSpace hp.continuous
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨x, hx, f, hsurj, hker⟩ := exists_surjective_monodromy hp y
  have hh := isAbelianization_hurewicz y
  let χ := hh.map hq f
  have he (g) : χ (hurewicz y g) = q (f g) := hh.map_apply_apply hq f g
  refine ⟨χ, fun b ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := hq.surjective b
    obtain ⟨a, rfl⟩ := hsurj g
    exact ⟨_, he a⟩
  rw [range_firstHomology_map _ hx, ← hker]
  ext a
  constructor
  · intro ha
    obtain ⟨g, rfl⟩ := (isAbelianization_hurewicz y).surjective a
    rw [MonoidHom.mem_ker, he, ← MonoidHom.mem_ker, hq.ker_eq,
      ← map_commutator_of_surjective hsurj] at ha
    obtain ⟨k, hk, hfk⟩ := ha
    rw [← hh.ker_eq] at hk
    change hurewicz y k = 1 at hk
    exact ⟨g * k⁻¹, by change f (g * k⁻¹) = 1; simp [hfk], by simp [hk]⟩
  · rintro ⟨g, hg, rfl⟩
    change f g = 1 at hg
    rw [MonoidHom.mem_ker, he, hg, map_one]

theorem index_firstHomology_map_of_quotient {G : Type*} [Group G] [MulAction G X]
    (hp : IsQuotientCoveringMap p G) :
    (FirstHomology.map ⟨p, hp.continuous⟩).range.index = Nat.card (Group.Abelianization G) := by
  obtain ⟨χ, hs, he⟩ := exists_firstHomology_quotient hp
    (Group.Abelianization.isAbelianization_of G)
  rw [← AddSubgroup.index_toSubgroup, ← he, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective χ hs]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

variable {G : Type*} [CommGroup G] [MulAction G X]

/-- For a connected abelian quotient covering, the first integral homology
of the base maps onto the covering group, with kernel the image from upstairs. -/
theorem exists_firstHomology_monodromy (hp : IsQuotientCoveringMap p G) :
    ∃ χ : Multiplicative (FirstHomology Y) →* G, Surjective χ ∧
      χ.ker = AddSubgroup.toSubgroup (FirstHomology.map ⟨p, hp.continuous⟩).range :=
  exists_firstHomology_quotient hp (q := MonoidHom.id G)
    ⟨surjective_id, MonoidHom.ker_id.trans (commutator_eq_bot _).symm⟩

theorem index_firstHomology_map_of_abelian (hp : IsQuotientCoveringMap p G) :
    (FirstHomology.map ⟨p, hp.continuous⟩).range.index = Nat.card G := by
  obtain ⟨χ, hs, he⟩ := exists_firstHomology_monodromy hp
  rw [← AddSubgroup.index_toSubgroup, ← he, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective χ hs]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

end ComplexGeometry
