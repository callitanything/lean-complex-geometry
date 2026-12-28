module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Additive groups of small cardinality
-/

public section

namespace ComplexGeometry

variable (G : Type*) [AddCommGroup G]

theorem equiv_klein_of_two_smul (hc : Nat.card G = 4) (he : ∀ g : G, 2 • g = 0) :
    Nonempty (G ≃+ ZMod 2 × ZMod 2) := by
  have hd : AddMonoid.exponent G ∣ 2 := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero he
  have hne : AddMonoid.exponent G ≠ 1 := by
    intro h
    let : Subsingleton G := AddMonoid.exp_eq_one_iff.mp h
    have hcard : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
    omega
  have hexp : AddMonoid.exponent G = 2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd).resolve_left hne
  let : IsAddKleinFour G := ⟨hc, hexp⟩
  exact IsAddKleinFour.nonempty_addEquiv

theorem equiv_zmod_of_one_or_prime {m : ℕ} (hc : Nat.card G = m) (hm : m = 1 ∨ m.Prime) :
    Nonempty (G ≃+ ZMod m) := by
  have hcyclic : IsAddCyclic G := by
    rcases hm with hm | hm
    · have hcard : Nat.card G = 1 := hc.trans hm
      let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact isAddCyclic_of_subsingleton
    · let : Fact m.Prime := ⟨hm⟩
      exact isAddCyclic_of_prime_card hc
  have e := (zmodAddCyclicAddEquiv hcyclic).symm
  rw [hc] at e
  exact ⟨e⟩

end ComplexGeometry
