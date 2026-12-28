module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The derived group of a central extension of a group with two generators
-/

public section

open Function
open scoped commutatorElement

namespace ComplexGeometry

theorem commutator_eq_zpowers_of_central_kernel
    {G A : Type*} [Group G] [CommGroup A] (p : G →* A)
    (hc : p.ker ≤ Subgroup.center G) (x y : G)
    (hg : ∀ a : A, ∃ m n : ℤ, a = p x ^ m * p y ^ n) :
    commutator G = Subgroup.zpowers ⁅x, y⁆ := by
  classical
  let H := Subgroup.zpowers ⁅x, y⁆
  have hk : ⁅x, y⁆ ∈ p.ker := by
    change p ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  have hcenter : H ≤ Subgroup.center G := Subgroup.zpowers_le.mpr (hc hk)
  let : H.Normal := Subgroup.normal_of_le_center hcenter
  let q : G →* G ⧸ H := QuotientGroup.mk' H
  have hqxy : Commute (q x) (q y) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr (Subgroup.mem_zpowers _)
  have hcentral (k : G) (hk : k ∈ Subgroup.center G) (a : G ⧸ H) : Commute (q k) a := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective H a
    change q k * q z = q z * q k
    rw [← map_mul, ← map_mul]
    exact congrArg q ((Subgroup.mem_center_iff.mp hk z).symm)
  have hrep (a : G ⧸ H) : ∃ (m n : ℤ) (k : G), k ∈ Subgroup.center G ∧
      a = q x ^ m * q y ^ n * q k := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective H a
    obtain ⟨m, n, hm⟩ := hg (p z)
    let k := (x ^ m * y ^ n)⁻¹ * z
    have hk : k ∈ p.ker := by
      change p ((x ^ m * y ^ n)⁻¹ * z) = 1
      rw [map_mul, map_inv, map_mul, map_zpow, map_zpow, hm]
      exact inv_mul_cancel _
    refine ⟨m, n, k, hc hk, ?_⟩
    have he : z = (x ^ m * y ^ n) * k := by simp [k, mul_assoc]
    conv_lhs => rw [he]
    simp only [map_mul, map_zpow]
    rfl
  have hcomm (a b : G ⧸ H) : Commute a b := by
    obtain ⟨m, n, k, hk, rfl⟩ := hrep a
    obtain ⟨m', n', k', hk', rfl⟩ := hrep b
    have hxx : Commute (q x ^ m) (q x ^ m') := (Commute.refl _).zpow_zpow _ _
    have hxy : Commute (q x ^ m) (q y ^ n') := hqxy.zpow_zpow _ _
    have hyx : Commute (q y ^ n) (q x ^ m') := hqxy.symm.zpow_zpow _ _
    have hyy : Commute (q y ^ n) (q y ^ n') := (Commute.refl _).zpow_zpow _ _
    have hb : Commute (q x ^ m * q y ^ n) (q x ^ m' * q y ^ n') :=
      (hxx.mul_right hxy).mul_left (hyx.mul_right hyy)
    exact (hb.mul_right (hcentral k' hk' _).symm).mul_left (hcentral k hk _)
  apply le_antisymm
  · change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ H
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    apply (QuotientGroup.eq_one_iff ⁅a, b⁆).mp
    change q ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (hcomm _ _)
  · apply Subgroup.zpowers_le.mpr
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet x y)

end ComplexGeometry
