module

public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Power coverings of the punctured unit disc
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

namespace UpperDisc

open Polynomial

variable {n : ℕ} (hn : 0 < n)

include hn in
theorem pow_mem_disc_iff (z : ℂ) : z ^ n ∈ disc ↔ z ∈ disc := by
  change z ^ n ≠ 0 ∧ ‖z ^ n‖ < 1 ↔ z ≠ 0 ∧ ‖z‖ < 1
  rw [norm_pow,pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne', Ne, pow_eq_zero_iff hn.ne']

def power (z : disc) : disc := ⟨z.val ^ n,(pow_mem_disc_iff hn z.val).mpr z.property⟩

theorem covering_power : IsCoveringMap (power hn) := by
  let e : disc ≃ₜ ((fun z : ℂ ↦ z ^ n) ⁻¹' (disc : Set ℂ)) :=
    Homeomorph.setCongr (Set.ext fun z ↦ (pow_mem_disc_iff hn z).symm)
  have hc : IsCoveringMap (fun z : ((fun w : ℂ ↦ w ^ n) ⁻¹' (disc : Set ℂ)) ↦
      (⟨z.val ^ n,z.property⟩ : disc)) :=
    ((isCoveringMapOn_npow n (show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')).mono
      (show (disc : Set ℂ) ⊆ {0}ᶜ from fun _ hz ↦ hz.1)).isCoveringMap_restrictPreimage
  exact hc.comp_homeomorph e

theorem surjective_power : Surjective (power hn) := by
  intro y
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y.val hn
  exact ⟨⟨z,(pow_mem_disc_iff hn z).mp (hz.symm ▸ y.property)⟩,Subtype.ext hz⟩

theorem card_fiber_power (y : disc) : Nat.card {x : disc // power hn x = y} = n := by
  classical
  let e : {x : disc // power hn x = y} ≃ ↥(nthRootsFinset n y.val) :=
    { toFun := fun x ↦ ⟨x.val.val,(mem_nthRootsFinset hn _).mpr (congrArg Subtype.val x.property)⟩
      invFun := fun z ↦
        have hz := (mem_nthRootsFinset hn _).mp z.property
        ⟨⟨z.val,(pow_mem_disc_iff hn _).mp (hz.symm ▸ y.property)⟩,Subtype.ext hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hp := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, nthRootsFinset_def,
    Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup y.property.1),
    hp.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ hn)]

end UpperDisc

end ComplexGeometry
