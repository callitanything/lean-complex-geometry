module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Order of a complex character

The order of a character is the cardinality of its image. Both sides
use zero in the infinite case.
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [Group G]

theorem orderOf_character_eq_card_range (χ : G →* ℂˣ) : orderOf χ = Nat.card χ.range := by
  classical
  have hpow : χ ^ Nat.card χ.range = 1 := by
    apply MonoidHom.ext
    intro g
    have h := pow_card_eq_one' (x := (⟨χ g, ⟨g, rfl⟩⟩ : χ.range))
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Subgroup.coe_pow,
      Subgroup.coe_one] using congrArg Subtype.val h
  have hleft : orderOf χ ∣ Nat.card χ.range := orderOf_dvd_of_pow_eq_one hpow
  by_cases hf : Finite χ.range
  · let : Finite χ.range := hf
    obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic χ.range)
    obtain ⟨g, hg⟩ := u.property
    have horder := congrArg (fun ψ : G →* ℂˣ ↦ ψ g) (pow_orderOf_eq_one χ)
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply] at horder
    have huorder : u ^ orderOf χ = 1 := by
      apply Subtype.ext
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, ← hg] using horder
    have hright : Nat.card χ.range ∣ orderOf χ := by
      rw [← hu]
      exact orderOf_dvd_of_pow_eq_one huorder
    exact Nat.dvd_antisymm hleft hright
  · have hzero : orderOf χ = 0 := by
      by_contra hn
      let : NeZero (orderOf χ) := ⟨hn⟩
      have hsub : χ.range ≤ rootsOfUnity (orderOf χ) ℂ := by
        rintro u ⟨g, rfl⟩
        apply (mem_rootsOfUnity _ _).2
        have h := congrArg (fun ψ : G →* ℂˣ ↦ ψ g) (pow_orderOf_eq_one χ)
        simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using h
      have hfinite : Finite χ.range := Finite.of_injective (Subgroup.inclusion hsub)
        (Subgroup.inclusion_injective hsub)
      exact hf hfinite
    let : Infinite χ.range := not_finite_iff_infinite.mp hf
    rw [hzero, Nat.card_eq_zero_of_infinite]

theorem orderOf_character_eq_of_generator (χ : G →* ℂˣ) (g : G)
    (hg : ∀ a : G, ∃ k : ℤ, g ^ k = a) : orderOf χ = orderOf (χ g) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply MonoidHom.ext
    intro a
    obtain ⟨k, rfl⟩ := hg a
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, map_zpow]
    rw [← zpow_natCast, zpow_comm, zpow_natCast]
    simp
  · apply orderOf_dvd_of_pow_eq_one
    have h := congrArg (fun ψ : G →* ℂˣ ↦ ψ g) (pow_orderOf_eq_one χ)
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using h

end ComplexGeometry
