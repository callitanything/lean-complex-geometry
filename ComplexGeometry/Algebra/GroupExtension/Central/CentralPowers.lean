module

public import ComplexGeometry.Algebra.GroupExtension.Central.TwoGenerators

/-!
# Commutators and finite-index restrictions of central extensions
-/

public section

open Function
open scoped commutatorElement

namespace ComplexGeometry

variable {G A : Type*} [Group G] [CommGroup A] (p : G →* A)
  (hc : p.ker ≤ Subgroup.center G)

include hc

omit hc in
private theorem commutator_mem_ker (x y : G) : ⁅x, y⁆ ∈ p.ker := by
  change p ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)

theorem commutatorElement_eq_of_proj_eq {x y z w : G}
    (hx : p x = p z) (hy : p y = p w) : ⁅x, y⁆ = ⁅z, w⁆ := by
  have hxk : x * z⁻¹ ∈ p.ker := by
    change p (x * z⁻¹) = 1
    rw [map_mul, map_inv, hx, mul_inv_cancel]
  have hyk : y * w⁻¹ ∈ p.ker := by
    change p (y * w⁻¹) = 1
    rw [map_mul, map_inv, hy, mul_inv_cancel]
  have hxc : ∀ t, Commute (x * z⁻¹) t := by
    intro t
    exact ((Subgroup.mem_center_iff.mp (hc hxk) t).symm)
  have hyc : ∀ t, Commute (y * w⁻¹) t := by
    intro t
    exact ((Subgroup.mem_center_iff.mp (hc hyk) t).symm)
  have hx1 : ⁅x, y⁆ = ⁅z, y⁆ := by
    calc
      ⁅x, y⁆ = ⁅(x * z⁻¹) * z, y⁆ := by simp [mul_assoc]
      _ = (x * z⁻¹) * ⁅z, y⁆ * (x * z⁻¹)⁻¹ * ⁅x * z⁻¹, y⁆ :=
        commutatorElement_mul_left_eq_conj_mul _ _ _
      _ = ⁅z, y⁆ := by
        rw [commutatorElement_eq_one_iff_commute.mpr (hxc y)]
        rw [(hxc ⁅z, y⁆).eq]
        simp [mul_assoc]
  have hy1 : ⁅z, y⁆ = ⁅z, w⁆ := by
    calc
      ⁅z, y⁆ = ⁅z, (y * w⁻¹) * w⁆ := by simp [mul_assoc]
      _ = ⁅z, y * w⁻¹⁆ * (y * w⁻¹) * ⁅z, w⁆ * (y * w⁻¹)⁻¹ :=
        commutatorElement_mul_right_eq_mul_conj _ _ _
      _ = ⁅z, w⁆ := by
        rw [commutatorElement_eq_one_iff_commute.mpr (hyc z).symm, one_mul]
        rw [(hyc ⁅z, w⁆).eq]
        simp [mul_assoc]
  exact hx1.trans hy1

theorem commutatorElement_pow_pow_of_central (x y : G) (m n : ℕ) :
    ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n) := by
  have hx : Commute x ⁅x, y⁆ :=
    (Subgroup.mem_center_iff.mp (hc (commutator_mem_ker p x y)) x)
  have hy : Commute y ⁅x ^ m, y⁆ :=
    (Subgroup.mem_center_iff.mp (hc (commutator_mem_ker p (x ^ m) y)) y)
  rw [← hy.commutatorElement_pow_right n, ← hx.commutatorElement_pow_left m, ← pow_mul]

theorem exists_ne_one_commutator_pow (h : commutator G ≠ ⊥)
    (ht : ∀ x ∈ p.ker, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ x y : G, ⁅x ^ n, y ^ n⁆ ≠ 1 := by
  have hnon : ∃ x y : G, ⁅x, y⁆ ≠ 1 := by
    by_contra hn'
    apply h
    apply le_antisymm ?_ bot_le
    change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ⊥
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change ⁅x, y⁆ = 1
    by_contra hne
    exact hn' ⟨x, y, hne⟩
  obtain ⟨x, y, hxy⟩ := hnon
  refine ⟨x, y, ?_⟩
  rw [commutatorElement_pow_pow_of_central p hc]
  intro hpow
  exact hxy (ht ⁅x, y⁆ (commutator_mem_ker p x y) (n * n) (Nat.mul_pos hn hn) hpow)

end ComplexGeometry
