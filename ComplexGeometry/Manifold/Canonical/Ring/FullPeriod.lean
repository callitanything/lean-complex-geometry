module

public import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# The first pluricanonical degree from a period on a progression

Combine the section count on a progression with vanishing outside
it. Both results allow a zero period.
-/

public section

open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {d : ℕ} (hd : 0 < d) {t : ℕ}

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
include hd in
theorem plurigenus_of_period_and_vanishing
    (h : ∀ k : ℕ, plurigenus E M (d * k) = if t ∣ k then 1 else 0)
    (hv : ∀ m : ℕ, ¬ d ∣ m → plurigenus E M m = 0) (m : ℕ) :
    plurigenus E M m = if d * t ∣ m then 1 else 0 := by
  by_cases hm : d ∣ m
  · obtain ⟨k, rfl⟩ := hm
    simpa only [Nat.mul_dvd_mul_iff_left hd] using h k
  · have hdt : ¬ d * t ∣ m := by
      intro hdiv
      apply hm
      exact dvd_trans (dvd_mul_right d t) hdiv
    simp [hv m hm, hdt]

theorem firstPluricanonicalDegree_eq_of_period
    (h : ∀ m : ℕ, plurigenus E M m = if t ∣ m then 1 else 0) :
    firstPluricanonicalDegree E M = t := by
  have hk : kodairaDimension E M ≤ 0 := by
    apply (kodairaDimension_le_zero_iff E M).mpr
    intro m hm
    rw [h m]
    split_ifs <;> omega
  have hdvd (m : ℕ) : firstPluricanonicalDegree E M ∣ m ↔ t ∣ m := by
    rw [← plurigenus_pos_iff_firstPluricanonicalDegree_dvd E M hk m, h m]
    split_ifs <;> simp_all
  apply Nat.dvd_antisymm
  · exact (hdvd t).mpr (dvd_refl t)
  · exact (hdvd (firstPluricanonicalDegree E M)).mp (dvd_refl _)

end ComplexGeometry
