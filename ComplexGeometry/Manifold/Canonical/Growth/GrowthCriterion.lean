module

import ComplexGeometry.Manifold.Canonical.Growth.LowerMultiples
import ComplexGeometry.Algebra.Polynomial.GrowthOnSupport
import ComplexGeometry.Manifold.Canonical.Growth.TaylorBound
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Lower growth on multiples and two-sided growth on the support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

/-- Every value above the bottom is an ordinary integer in the dimension range. -/
theorem exists_nat_kodairaDimension (h : kodairaDimension E M ≠ ⊥) :
    ∃ k : ℕ, k ≤ finrank ℂ E ∧ kodairaDimension E M = (k : WithBot ℕ∞) := by
  have hb := kodairaDimension_le_finrank E M
  cases he : kodairaDimension E M with
  | bot => exact (h he).elim
  | coe n =>
    rw [he] at hb
    have hn : n ≤ (finrank ℂ E : ℕ∞) := WithBot.coe_le_coe.mp hb
    lift n to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hn
    exact ⟨n, by exact_mod_cast hn, rfl⟩

variable [ConnectedSpace M]

/-- A positive step is essential, since the degree-zero piece is always nonzero. -/
theorem nat_le_kodairaDimension_iff_lower_multiples (k : ℕ) :
    (k : WithBot ℕ∞) ≤ kodairaDimension E M ↔
      ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + 1) ^ k ≤ plurigenus E M (d * n) := by
  refine ⟨exists_plurigenus_lower_multiples E M, ?_⟩
  rintro ⟨d, hd, h⟩
  have hne : kodairaDimension E M ≠ ⊥ := by
    intro he
    have hz := (kodairaDimension_eq_bot_iff E M).mp he d hd
    have hp := h 1
    rw [mul_one, hz] at hp
    exact (not_lt_of_ge hp) (by positivity)
  obtain ⟨r, _, hr⟩ := exists_nat_kodairaDimension E M hne
  obtain ⟨C, _, hC⟩ := plurigenus_bound_of_kodairaDimension_le E M hr.le
  have hk : k ≤ r := exponent_le_of_growth (fun n ↦ (h n).trans (hC (d * n)))
  rw [hr]
  exact_mod_cast hk

/-- A common lower estimate in all degrees admitting sections. -/
theorem plurigenus_lower_on_support {k : ℕ} (hk : (k : WithBot ℕ∞) ≤ kodairaDimension E M) :
    ∃ B : ℕ, 0 < B ∧ ∀ m, 0 < plurigenus E M m →
      (m + 1) ^ k ≤ B * plurigenus E M m := by
  obtain ⟨d, hd, h⟩ := exists_plurigenus_lower_multiples E M hk
  apply exists_bound_on_support hd h
  intro i j hi hj
  have := plurigenus_add E M hi hj
  omega

/-- At finite Kodaira dimension the two estimates use the same exponent.
A vanishing plurigenus is allowed in the lower estimate. -/
theorem plurigenera_two_sided {k : ℕ} (hk : kodairaDimension E M = (k : WithBot ℕ∞)) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ m : ℕ,
      plurigenus E M m ≤ C * (m + 1) ^ k ∧
      (0 < plurigenus E M m → (m + 1) ^ k ≤ B * plurigenus E M m) := by
  obtain ⟨B, hB, hb⟩ := plurigenus_lower_on_support E M hk.ge
  obtain ⟨C, hC, hc⟩ := plurigenus_bound_of_kodairaDimension_le E M hk.le
  exact ⟨B, C, hB, hC, fun m ↦ ⟨hc m, hb m⟩⟩

end ComplexGeometry
