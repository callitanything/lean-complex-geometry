module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# An independent subgroup of the torsion of an elliptic curve
-/

public section

namespace ComplexGeometry

theorem exists_independent_period {G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card {x : G // p • x = 0} = p ^ 2)
    (T : AddSubgroup G) (hT : ∀ x ∈ T, p • x = 0)
    (b : G) (hb : p • b = 0) (hne : b ∉ T) :
    ∃ t ∈ T, (addOrderOf t = 1 ∨ addOrderOf t = p) ∧
      ∀ x ∈ T, ∃ k : ℕ, k < addOrderOf t ∧ x = k • t := by
  classical
  let P : AddSubgroup G := (nsmulAddMonoidHom p).ker
  have hPcard : Nat.card P = p ^ 2 := hcard
  let : Finite P := Nat.finite_of_card_ne_zero (by rw [hPcard]; exact pow_ne_zero _ hp.ne_zero)
  have hTP : T ≤ P := by
    intro x hx
    exact hT x hx
  let : Finite T := Finite.of_injective (AddSubgroup.inclusion hTP)
    (AddSubgroup.inclusion_injective hTP)
  have hproper : (T : Set G) ⊂ (P : Set G) := by
    refine ⟨hTP, ?_⟩
    intro h
    apply hne
    exact h (show b ∈ (P : Set G) from hb)
  have hlt : Nat.card T < p ^ 2 := by
    have h := Set.ncard_lt_ncard hproper (Set.toFinite (P : Set G))
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
    change Nat.card T < Nat.card P at h
    rwa [hPcard] at h
  have hdvd : Nat.card T ∣ p ^ 2 := hPcard ▸ AddSubgroup.card_dvd_of_le hTP
  obtain ⟨j, hj, hcardT⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcases : Nat.card T = 1 ∨ Nat.card T = p := by
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjcases with hj0 | hj1 | hj2
    · left; simpa [hj0] using hcardT
    · right; simpa [hj1] using hcardT
    · rw [hj2] at hcardT
      omega
  have hdvd' : Nat.card T ∣ p := by
    rcases hcases with h | h <;> rw [h]; simp
  let : Fact p.Prime := ⟨hp⟩
  let : IsAddCyclic T := isAddCyclic_of_card_dvd_prime hdvd'
  obtain ⟨t, ht⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic T)
  have htcard : addOrderOf t = Nat.card T := addOrderOf_eq_card_of_zmultiples_eq_top ht
  have htG : addOrderOf (t : G) = Nat.card T :=
    (addOrderOf_injective T.subtype Subtype.val_injective t).trans htcard
  refine ⟨t, t.property, ?_, ?_⟩
  · rw [htG]
    exact hcases
  · intro x hx
    let x' : T := ⟨x, hx⟩
    have hx' : x' ∈ AddSubgroup.zmultiples t := by rw [ht]; exact AddSubgroup.mem_top _
    have hh := (isOfFinAddOrder_of_finite t).mem_zmultiples_iff_mem_range_addOrderOf.mp hx'
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hh
    refine ⟨k, ?_, ?_⟩
    · simpa [htG, htcard] using Finset.mem_range.mp hk
    · exact (congrArg Subtype.val hkx).symm

end ComplexGeometry
