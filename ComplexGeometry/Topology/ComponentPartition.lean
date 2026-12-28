module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting connected components via a finite closed partition
-/

public section

open Set Function

namespace ComplexGeometry

theorem card_connectedComponents_of_partition {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (S : ι → Set X) (hc : ∀ i, IsClosed (S i)) (hk : ∀ i, IsConnected (S i))
    (h : ∀ x, ∃! i, x ∈ S i) :
    Nat.card (ConnectedComponents X) = Nat.card ι := by
  classical
  have hclopen (i : ι) : IsClopen (S i) := by
    refine ⟨hc i, ?_⟩
    apply isClosed_compl_iff.mp
    have heq : (S i)ᶜ = ⋃ j : {j : ι // j ≠ i}, S j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, hu⟩ := h x
        have hji : j ≠ i := by
          intro he
          subst j
          exact hx hj
        exact mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
      · intro hx hxi
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact j.property ((h x).unique hj hxi)
    rw [heq]
    exact isClosed_iUnion_of_finite (fun j ↦ hc j.val)
  let p : ι → X := fun i ↦ (hk i).1.choose
  have hp (i : ι) : p i ∈ S i := (hk i).1.choose_spec
  let f : ι → ConnectedComponents X := fun i ↦ (p i : ConnectedComponents X)
  have hf : Bijective f := by
    constructor
    · intro i j hij
      have hcomp : p i ∈ connectedComponent (p j) := ConnectedComponents.coe_eq_coe'.mp hij
      have hij' : p i ∈ S j := (hclopen j).connectedComponent_subset (hp j) hcomp
      exact (h (p i)).unique (hp i) hij'
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi, _⟩ := h x
      refine ⟨i, ?_⟩
      apply ConnectedComponents.coe_eq_coe'.mpr
      exact (hk i).subset_connectedComponent hi (hp i)
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end ComplexGeometry
