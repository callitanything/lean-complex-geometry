module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Orders of holomorphic lines and the canonical order

The order of an element of the Picard group is zero for infinite order.
This matches the convention for the order of the canonical bundle.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

namespace LineCocycle

variable (L : LineCocycle E M ι)

theorem picardClass_power (m : ℤ) :
    (L.power m).picardClass = L.picardClass ^ m := by
  induction m using Int.induction_on with
  | zero =>
    simpa [picardClass_trivial] using (L.powerZeroIso).picardClass_eq
  | succ n ih =>
    have he := (L.powerAddIso n 1).picardClass_eq
    rw [picardClass_tensor, ih, L.power_one] at he
    simpa [zpow_add] using he.symm
  | pred n ih =>
    have he := (L.powerAddIso (-(n : ℤ)) (-1)).picardClass_eq
    rw [picardClass_tensor, ih, picardClass_dual] at he
    simpa [sub_eq_add_neg, zpow_add] using he.symm

theorem isTrivial_power_iff (m : ℤ) :
    (L.power m).IsTrivial ↔ (orderOf L.picardClass : ℤ) ∣ m := by
  rw [orderOf_dvd_iff_zpow_eq_one, ← L.picardClass_power, picardClass_eq_one_iff]

theorem isTrivial_natPower_iff (n : ℕ) :
    (L.power n).IsTrivial ↔ orderOf L.picardClass ∣ n := by
  simpa only [Int.natCast_dvd_natCast] using L.isTrivial_power_iff (n : ℤ)

theorem isTorsion_iff_isOfFinOrder :
    L.IsTorsion ↔ IsOfFinOrder L.picardClass := by
  rw [IsTorsion, isOfFinOrder_iff_pow_eq_one]
  simp only [← zpow_natCast, ← L.picardClass_power, picardClass_eq_one_iff]

theorem isTrivial_iff_orderOf_eq_one :
    L.IsTrivial ↔ orderOf L.picardClass = 1 := by
  rw [orderOf_eq_one_iff, picardClass_eq_one_iff]

theorem Iso.isTorsion_iff {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    (e : L.Iso K) : L.IsTorsion ↔ K.IsTorsion := by
  rw [isTorsion_iff_isOfFinOrder, isTorsion_iff_isOfFinOrder, e.picardClass_eq]

end LineCocycle

variable (E M) [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem isTrivial_canonicalLine_power_iff (m : ℤ) :
    ((canonicalLine E M).power m).IsTrivial ↔ m ∈ trivialDegrees E M := by
  change (∃ t : ((canonicalLine E M).power m).sections, ∀ x, t.val x ≠ 0) ↔ _
  rw [canonicalLine_sections, mem_trivialDegrees_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, hn⟩
    exact ⟨t, ht, hn⟩
  · rintro ⟨t, ht, hn⟩
    exact ⟨⟨t, ht⟩, hn⟩

theorem orderOf_canonicalLine : orderOf (canonicalLine E M).picardClass = canonicalOrder E M := by
  apply Nat.dvd_antisymm
  · have h : ((canonicalLine E M).power (canonicalOrder E M : ℤ)).IsTrivial :=
      (isTrivial_canonicalLine_power_iff E M _).mpr
        ((mem_trivialDegrees_iff_order_dvd E M _).mpr (dvd_refl _))
    exact_mod_cast ((canonicalLine E M).isTrivial_power_iff _).mp h
  · have h : ((canonicalLine E M).power (orderOf (canonicalLine E M).picardClass : ℤ)).IsTrivial :=
      ((canonicalLine E M).isTrivial_power_iff _).mpr (dvd_refl _)
    have hd := (mem_trivialDegrees_iff_order_dvd E M _).mp
      ((isTrivial_canonicalLine_power_iff E M _).mp h)
    exact_mod_cast hd

theorem isTorsion_canonicalLine_iff :
    (canonicalLine E M).IsTorsion ↔ 0 < canonicalOrder E M := by
  rw [LineCocycle.isTorsion_iff_isOfFinOrder, ← orderOf_pos_iff, orderOf_canonicalLine]

variable {E M}

theorem LineCocycle.picardClass_twist (L : LineCocycle E M ι) (m : ℤ) :
    (L.twist m).picardClass = L.picardClass * (canonicalLine E M).picardClass ^ m := by
  rw [twist, picardClass_tensor, picardClass_power]

end ComplexGeometry
