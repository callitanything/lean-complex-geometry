module

import ComplexGeometry.Manifold.Canonical.Ring.Growth
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Recovering the Kodaira dimension from a progression of plurigenera

A bound on the progression indexed by a fixed positive integer bounds
all degrees. A zero period means vanishing in every positive degree.
-/

public section

open scoped Manifold ContDiff ENat

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {d : ℕ} (hd : 0 < d)

include hd

variable (E M) in
theorem plurigenus_le_mul (m : ℕ) :
    plurigenus E M m ≤ plurigenus E M (d * m) := by
  by_cases hz : plurigenus E M m = 0
  · simp [hz]
  · have hp : 0 < plurigenus E M m := Nat.pos_of_ne_zero hz
    have hl := plurigenus_mul_lower_bound E M hp d
    have hi : plurigenus E M m - 1 ≤ d * (plurigenus E M m - 1) :=
      Nat.le_mul_of_pos_left _ hd
    omega

theorem kodairaDimension_le_of_plurigenus_bound_multiples (r C : ℕ)
    (h : ∀ m, plurigenus E M (d * m) ≤ C * (m + 1) ^ r) :
    kodairaDimension E M ≤ (r : WithBot ℕ∞) := by
  apply kodairaDimension_le_of_plurigenus_bound r C
  intro m
  exact (plurigenus_le_mul E M hd m).trans (h m)

theorem kodairaDimension_eq_one_of_linear_multiples (C : ℕ)
    (h : ∀ m, plurigenus E M (d * m) ≤ C * (m + 1))
    (hp : ∃ m, 0 < m ∧ 1 < plurigenus E M (d * m)) :
    kodairaDimension E M = 1 := by
  have hle : kodairaDimension E M ≤ 1 := by
    apply kodairaDimension_le_of_plurigenus_bound_multiples hd 1 C
    intro m
    simpa using h m
  have hpos : 0 < kodairaDimension E M := by
    apply (kodairaDimension_pos_iff E M).mpr
    obtain ⟨m, hm, hpm⟩ := hp
    exact ⟨d * m, Nat.mul_pos hd hm, hpm⟩
  apply le_antisymm hle
  cases he : kodairaDimension E M with
  | bot => simp [he] at hpos
  | coe z =>
    change (↑(1 : ℕ∞) : WithBot ℕ∞) ≤ ↑z
    apply WithBot.coe_le_coe.mpr
    apply Order.one_le_iff_pos.mpr
    simpa [he] using hpos

theorem kodairaDimension_of_period_multiples (t : ℕ)
    (h : ∀ m, 0 < m → plurigenus E M (d * m) = if t ∣ m then 1 else 0) :
    kodairaDimension E M = if t = 0 then ⊥ else 0 := by
  by_cases ht : t = 0
  · subst t
    simp only [ite_true]
    apply (kodairaDimension_eq_bot_iff_multiples E M hd).mpr
    intro m hm
    rw [h m hm]
    simp [Nat.ne_of_gt hm]
  · simp only [ht, ite_false]
    have htpos : 0 < t := Nat.pos_of_ne_zero ht
    have hle : kodairaDimension E M ≤ 0 := by
      apply (kodairaDimension_le_zero_iff_multiples E M hd).mpr
      intro m hm
      rw [h m hm]
      split <;> omega
    apply (kodairaDimension_eq_zero_iff E M).mpr
    refine ⟨(kodairaDimension_le_zero_iff E M).mp hle, d * t, Nat.mul_pos hd htpos, ?_⟩
    simpa using h t htpos

end ComplexGeometry
