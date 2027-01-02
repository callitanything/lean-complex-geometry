module

import ComplexGeometry.Algebra.Character.InvariantCharacters
public import Mathlib.GroupTheory.Commutator.Basic
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
import Lean.Meta.Tactic.NormCast
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Extending real characters across a subgroup of finite index in class two
-/

public section

open Function
open scoped commutatorElement

namespace ComplexGeometry

theorem characterPullback_bijective_of_class_two {G : Type*} [Group G]
    (hc : ∀ a b : G, Commute a ⁅a, b⁆) (H : Subgroup G) [H.FiniteIndex] :
    Bijective (characterPullback H.subtype) := by
  have hrange : H.subtype.range = H := Subgroup.range_subtype H
  have hfi : H.subtype.range.FiniteIndex := by rw [hrange]; infer_instance
  constructor
  · exact characterPullback_injective_of_finiteIndex H.subtype hfi
  · rw [← LinearMap.range_eq_top, range_characterPullback H.subtype Subtype.val_injective hfi]
    apply top_unique
    intro χ hχ x y g he
    obtain ⟨k, hk, _, hg⟩ := H.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := H)) g⁻¹
    let a : H := ⟨g⁻¹ ^ k, hg⟩
    have hcomm : ⁅a, x⁆ = (y * x⁻¹) ^ k := by
      apply Subtype.ext
      change ⁅(g⁻¹ : G) ^ k, (x : G)⁆ = ((y : G) * (x : G)⁻¹) ^ k
      rw [← (hc g⁻¹ x).commutatorElement_pow_left]
      congr 1
      simp only [commutatorElement_def, inv_inv]
      change g⁻¹ * (x : G) * g = (y : G) at he
      rw [he]
    have hz : χ (Additive.ofMul ⁅a, x⁆) = 0 := by
      simp [commutatorElement_def, add_assoc, add_comm]
    rw [hcomm] at hz
    simp only [ofMul_pow, map_nsmul] at hz
    have hz' : χ (Additive.ofMul (y * x⁻¹)) = 0 := by
      apply nsmul_right_injective hk.ne'
      simpa using hz
    simp only [ofMul_mul, ofMul_inv, map_add, map_neg] at hz'
    linarith

end ComplexGeometry
