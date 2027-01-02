module

import ComplexGeometry.Manifold.Canonical.Ring.Torsion
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Order of the canonical bundle

The nonnegative generator of the subgroup of degrees with a nowhere-zero section
is zero exactly when the canonical bundle has infinite order. In the torsion case
the generator gives the precise period of the plurigenera.
-/

public noncomputable section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The least positive degree of a trivial tensor power of the canonical line, or zero if no such
degree exists. The manifold is modeled on a complex normed space. -/
def canonicalOrder : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (d : ℤ) ∈ trivialDegrees E M}

theorem mem_trivialDegrees_iff_order_dvd (m : ℤ) :
    m ∈ trivialDegrees E M ↔ (canonicalOrder E M : ℤ) ∣ m := by
  classical
  by_cases he : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ trivialDegrees E M
  · have hmin : 0 < canonicalOrder E M ∧
        (canonicalOrder E M : ℤ) ∈ trivialDegrees E M :=
      Nat.sInf_mem (show {d : ℕ | 0 < d ∧ (d : ℤ) ∈ trivialDegrees E M}.Nonempty from he)
    constructor
    · intro hm
      have hdpos : (0 : ℤ) < canonicalOrder E M := by exact_mod_cast hmin.1
      have hr : m % (canonicalOrder E M : ℤ) ∈ trivialDegrees E M := by
        have hs := (trivialDegrees E M).sub_mem hm
          ((trivialDegrees E M).zsmul_mem hmin.2 (m / (canonicalOrder E M : ℤ)))
        simpa [Int.emod_def, zsmul_eq_mul, mul_comm] using hs
      have hr0 := Int.emod_nonneg m (ne_of_gt hdpos)
      have hrlt := Int.emod_lt_of_pos m hdpos
      have hrem : m % (canonicalOrder E M : ℤ) = 0 := by
        by_contra hn
        have hp : 0 < (m % (canonicalOrder E M : ℤ)).toNat := by omega
        have hmem : ((m % (canonicalOrder E M : ℤ)).toNat : ℤ) ∈ trivialDegrees E M := by
          simpa [Int.toNat_of_nonneg hr0] using hr
        have hle : canonicalOrder E M ≤ (m % (canonicalOrder E M : ℤ)).toNat :=
          Nat.sInf_le ⟨hp, hmem⟩
        omega
      exact Int.dvd_of_emod_eq_zero hrem
    · exact mem_trivialDegrees_of_dvd hmin.2
  · have hz : canonicalOrder E M = 0 := by
      unfold canonicalOrder
      have hs : {d : ℕ | 0 < d ∧ (d : ℤ) ∈ trivialDegrees E M} = ∅ := by
        exact Set.eq_empty_of_forall_notMem (fun d hd ↦ he ⟨d, hd⟩)
      rw [hs, Nat.sInf_empty]
    rw [hz]
    simp only [Nat.cast_zero, zero_dvd_iff]
    constructor
    · intro hm
      by_contra hn
      have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hn
      have habs : (m.natAbs : ℤ) ∈ trivialDegrees E M := by
        rw [Int.natCast_natAbs]
        rcases le_total 0 m with h | h
        · simpa [abs_of_nonneg h] using hm
        · simpa [abs_of_nonpos h] using (trivialDegrees E M).neg_mem hm
      exact he ⟨m.natAbs, hpos, habs⟩
    · rintro rfl
      exact (trivialDegrees E M).zero_mem

theorem canonicalOrder_eq_zero_iff :
    canonicalOrder E M = 0 ↔ trivialDegrees E M = ⊥ := by
  constructor
  · intro h
    apply le_antisymm ?_ bot_le
    intro m hm
    change m = 0
    have hd := (mem_trivialDegrees_iff_order_dvd E M m).mp hm
    simpa [h] using hd
  · intro h
    by_contra hne
    have hmem : (canonicalOrder E M : ℤ) ∈ trivialDegrees E M :=
      (mem_trivialDegrees_iff_order_dvd E M _).mpr (dvd_refl _)
    rw [h] at hmem
    have hz : (canonicalOrder E M : ℤ) = 0 := by simpa using hmem
    exact hne (Int.natCast_eq_zero.mp hz)

theorem canonicalOrder_eq_one_iff :
    canonicalOrder E M = 1 ↔ (1 : ℤ) ∈ trivialDegrees E M := by
  constructor
  · intro h
    apply (mem_trivialDegrees_iff_order_dvd E M 1).mpr
    simp [h]
  · intro h
    have hd := (mem_trivialDegrees_iff_order_dvd E M 1).mp h
    have hpos : 0 < canonicalOrder E M := by
      by_contra hn
      have hz : canonicalOrder E M = 0 := Nat.eq_zero_of_not_pos hn
      simp [hz] at hd
    have hle : canonicalOrder E M ≤ 1 := Nat.sInf_le ⟨by decide, h⟩
    omega

variable [CompactSpace M] [PreconnectedSpace M] [Nonempty M]

/-- For finite order, divisibility decides the dimension, including in negative degrees. -/
theorem finrank_canonicalPower_of_order (h : 0 < canonicalOrder E M) (m : ℤ) :
    finrank ℂ (canonicalPower E M m) = if (canonicalOrder E M : ℤ) ∣ m then 1 else 0 := by
  have hm : (canonicalOrder E M : ℤ) ∈ trivialDegrees E M :=
    (mem_trivialDegrees_iff_order_dvd E M _).mpr (dvd_refl _)
  simpa only [mem_trivialDegrees_iff_order_dvd] using
    (finrank_canonicalPower_of_torsion h hm m)

end ComplexGeometry
