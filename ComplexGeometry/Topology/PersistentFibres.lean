module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Avoiding a relatively nowhere dense part of a finite projection

Suppose each point of a finite fibre persists under small changes of the
base point. Maximize the number of points in the good open set. A bad
point could be approximated by a new good point while all previous
good points persist in disjoint neighborhoods.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

theorem exists_fibre_subset_of_persistence {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {U : Set X} {Z G : Set (X × Y)} {n : ℕ}
    (ho : IsOpen U) (hn : U.Nonempty) (hg : IsOpen G)
    (hb : ∀ x ∈ U, ∀ t : Finset Y, (∀ y ∈ t, (x, y) ∈ Z) → t.card ≤ n)
    (hp : ∀ x ∈ U, ∀ y, (x, y) ∈ Z → ∀ V ∈ 𝓝 (x, y),
      ∀ᶠ u in 𝓝 x, ∃ v, (u, v) ∈ V ∧ (u, v) ∈ Z)
    (hd : ∀ x ∈ U, ∀ y, (x, y) ∈ Z → (x, y) ∈ closure (Z ∩ G)) :
    ∃ x ∈ U, ∀ y, (x, y) ∈ Z → (x, y) ∈ G := by
  classical
  let P (k : ℕ) : Prop := ∃ x ∈ U, ∃ t : Finset Y, t.card = k ∧
    ∀ y ∈ t, (x, y) ∈ Z ∩ G
  have p0 : P 0 := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, ∅, by simp, by simp⟩
  let m := Nat.findGreatest P n
  obtain ⟨x, hx, t, htcard, ht⟩ := Nat.findGreatest_spec (Nat.zero_le n) p0
  have hmax {u : X} (hu : u ∈ U) (q : Finset Y)
      (hq : ∀ v ∈ q, (u, v) ∈ Z ∩ G) : q.card ≤ m := by
    apply Nat.le_findGreatest (hb u hu q (fun v hv ↦ (hq v hv).1))
    exact ⟨u, hu, q, rfl, hq⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hyG
  have hyt : y ∉ t := by
    intro h
    exact hyG (ht y h).2
  obtain ⟨W, hW, hdis⟩ := (Set.toFinite (↑(insert y t) : Set Y)).t2_separation
  have hev : ∀ᶠ u in 𝓝 x, ∀ a ∈ t, ∃ v, (u, v) ∈ Z ∩ G ∧ v ∈ W a := by
    apply (eventually_all_finset t).mpr
    intro a ha
    have haG := ht a ha
    have hneigh : G ∩ (Set.univ ×ˢ W a) ∈ 𝓝 (x, a) :=
      (hg.inter (isOpen_univ.prod (hW a).2)).mem_nhds ⟨haG.2, trivial, (hW a).1⟩
    filter_upwards [hp x hx a haG.1 _ hneigh] with u hu
    obtain ⟨v, hv, hvZ⟩ := hu
    exact ⟨v, ⟨hvZ, hv.1⟩, hv.2.2⟩
  have hnx : {u | u ∈ U ∧ ∀ a ∈ t, ∃ v, (u, v) ∈ Z ∩ G ∧ v ∈ W a} ∈ 𝓝 x :=
    by filter_upwards [ho.mem_nhds hx, hev] with u hu hv; exact ⟨hu, hv⟩
  have hnxy : ({u | u ∈ U ∧ ∀ a ∈ t, ∃ v, (u, v) ∈ Z ∩ G ∧ v ∈ W a} ×ˢ W y) ∈ 𝓝 (x, y) :=
    prod_mem_nhds hnx ((hW y).2.mem_nhds (hW y).1)
  obtain ⟨⟨u,v⟩, huv, hv⟩ := mem_closure_iff_nhds.mp (hd x hx y hy) _ hnxy
  obtain ⟨hu, hex⟩ := huv.1
  choose f hf using fun a (ha : a ∈ t) ↦ hex a ha
  let q : Finset Y := t.attach.image (fun a ↦ f a.val a.property)
  have hq (w : Y) (hw : w ∈ q) : (u, w) ∈ Z ∩ G := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (hf a.val a.property).1
  have hinj : Function.Injective (fun a : {a // a ∈ t} ↦ f a.val a.property) := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hda : a.val ∈ (↑(insert y t) : Set Y) := by simp
    have hdb : b.val ∈ (↑(insert y t) : Set Y) := by simp
    have hdab := hdis hda hdb hne
    have hab' : f a.val a.property = f b.val b.property := hab
    exact Set.disjoint_left.mp hdab (hf a.val a.property).2 (hab'.symm ▸ (hf b.val b.property).2)
  have hcard : q.card = t.card := by
    dsimp only [q]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hvq : v ∉ q := by
    intro hvq
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hvq
    have hda : a.val ∈ (↑(insert y t) : Set Y) := by simp
    have hdy : y ∈ (↑(insert y t) : Set Y) := by simp
    have hne : a.val ≠ y := fun h ↦ hyt (h ▸ a.property)
    exact Set.disjoint_left.mp (hdis hda hdy hne) (he ▸ (hf a.val a.property).2) huv.2
  have hnew := hmax hu (insert v q) (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hv
    · exact hq w hw)
  rw [Finset.card_insert_of_notMem hvq, hcard, htcard] at hnew
  exact Nat.not_succ_le_self m hnew

end ComplexGeometry
