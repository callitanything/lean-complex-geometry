module

import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# Negative powers of a line with a nonzero effective divisor

A nonzero section of the negative power would give a nonzero
section of a trivial line with a zero.
-/

public section

open Function Module
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M]
  {L : LineCocycle E M ι} {s : L.sections} {x : M} {n : ℤ}

theorem negative_power_sections_eq_bot (hs : s ≠ 0) (hx : s.val x = 0) (hn : n < 0) :
    (L.power n).sections = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  by_contra hv0
  let v' : (L.power n).sections := ⟨v, hv⟩
  have hv' : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  let k : ℕ := (-n).toNat
  have hk : (k : ℤ) = -n := Int.toNat_of_nonneg (le_of_lt (neg_pos.mpr hn))
  have hkpos : 0 < k := by omega
  let A := (L.power k).tensor (L.power n)
  let z : A.sections := (L.power k).tensorSections (L.power n) (L.powSection s k) v'
  have hz : z ≠ 0 := tensorSections_ne_zero (powSection_ne_zero hs k) hv'
  have hc : A.picardClass = 1 := by
    rw [picardClass_tensor, L.picardClass_power, L.picardClass_power, ← zpow_add, hk]
    simp
  have ht : A.IsTorsion := by
    rw [isTorsion_iff_isOfFinOrder, hc]
    exact IsOfFinOrder.one
  have hzero : z.val x = 0 := by
    change s.val x ^ k * v'.val x = 0
    rw [hx, zero_pow hkpos.ne', zero_mul]
  exact (ht.nowhere_zero hz x) hzero

theorem finrank_negative_power (hs : s ≠ 0) (hx : s.val x = 0) (hn : n < 0) :
    finrank ℂ (L.power n).sections = 0 := by
  rw [negative_power_sections_eq_bot hs hx hn, finrank_bot]

end ComplexGeometry.LineCocycle
