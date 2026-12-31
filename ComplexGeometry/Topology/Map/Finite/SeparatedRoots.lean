module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Finset.Card

/-!
# Separating a family of persistent points of constant cardinality

Choose pairwise disjoint neighborhoods around the points of the central
fiber. Persistence gives one point in each, exhausting every nearby
fiber.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {S : X → Finset Y} {a : X}

theorem exists_isolating_neighborhoods_of_persistence
    (hp : ∀ y ∈ S a, ∀ V ∈ 𝓝 y, ∀ᶠ b in 𝓝 a, ∃ z ∈ S b, z ∈ V)
    (hc : ∀ᶠ b in 𝓝 a, (S b).card = (S a).card) :
    ∃ V : Y → Set Y, (∀ y ∈ S a, V y ∈ 𝓝 y) ∧
      ∀ᶠ b in 𝓝 a, ∀ y ∈ S a, ∃! z, z ∈ S b ∧ z ∈ V y := by
  classical
  obtain ⟨V, hV, hdis⟩ := (Set.toFinite (↑(S a) : Set Y)).t2_separation
  refine ⟨V, fun y hy ↦ (hV y).2.mem_nhds (hV y).1, ?_⟩
  have he : ∀ᶠ b in 𝓝 a, ∀ y ∈ S a, ∃ z ∈ S b, z ∈ V y := by
    apply (eventually_all_finset (S a)).mpr
    intro y hy
    exact hp y hy (V y) ((hV y).2.mem_nhds (hV y).1)
  filter_upwards [he, hc] with b hb hcard
  choose f hf using fun y (hy : y ∈ S a) ↦ hb y hy
  let q : Finset Y := (S a).attach.image (fun y ↦ f y.val y.property)
  have hsub : q ⊆ S b := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (hf y.val y.property).1
  have hinj : Function.Injective (fun y : {y // y ∈ S a} ↦ f y.val y.property) := by
    intro y z hyz
    apply Subtype.ext
    by_contra hne
    have hd := hdis y.property z.property hne
    have heq : f y.val y.property = f z.val z.property := hyz
    exact Set.disjoint_left.mp hd (hf y.val y.property).2 (heq.symm ▸ (hf z.val z.property).2)
  have hqcard : q.card = (S a).card := by
    dsimp only [q]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hq : q = S b := Finset.eq_of_subset_of_card_le hsub (by rw [hqcard, hcard])
  intro y hy
  refine ⟨f y hy, ⟨(hf y hy).1, (hf y hy).2⟩, ?_⟩
  intro z hz
  have hzq : z ∈ q := hq.symm ▸ hz.1
  obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hzq
  have hwy : w.val = y := by
    by_contra hne
    have hd := hdis w.property hy hne
    exact Set.disjoint_left.mp hd (hwz ▸ (hf w.val w.property).2) hz.2
  subst y
  exact hwz.symm

end ComplexGeometry
