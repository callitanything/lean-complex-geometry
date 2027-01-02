module

import ComplexGeometry.Manifold.Canonical.Growth.Ratios
import ComplexGeometry.Manifold.Canonical.Growth.GrowthCriterion
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios
import ComplexGeometry.Manifold.Canonical.Growth.DimensionShift
import ComplexGeometry.Manifold.Canonical.Growth.HomogeneousGenerators

/-!
# Comparing Kodaira and algebraic dimension via one pluricanonical system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

open scoped ENat

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable (E M) [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The ratios of a single positive pluricanonical system suffice. -/
theorem nat_le_kodairaDimension_iff_independent_ratios (k : ℕ) :
    (k : WithBot ℕ∞) ≤ kodairaDimension E M ↔
      ∃ d : ℕ, 0 < d ∧ ∃ (s : Fin (k + 1) → canonicalPower E M (d : ℤ))
        (ht : Dense {x | (s 0).val x ≠ 0}), AlgebraicIndependent ℂ
          (fun i : Fin k ↦ meromorphicQuotient (L := (canonicalLine E M).power d)
            (s i.succ) (s 0) ht) := by
  constructor
  · intro hk
    obtain ⟨d, hd, s, hs⟩ := exists_independent_canonicalTerms E M
      ((nat_le_kodairaDimension_iff_trdeg E M k).mp hk)
    exact ⟨d, hd, s, independent_canonical_ratios s hs⟩
  · rintro ⟨d, hd, s, ht, hs⟩
    rw [nat_le_kodairaDimension_iff_lower_multiples]
    refine ⟨d * (k + 1), by positivity, fun n ↦ ?_⟩
    have h := finrank_power_lower_of_independent_ratios (L := (canonicalLine E M).power d)
      (k := k) s ht hs n ((k + 1) * n) (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [LineCocycle.power_power, canonicalLine_sections, ← Nat.cast_mul, ← mul_assoc] at h
    exact h

theorem nat_le_algebraicDimension_of_le_kodairaDimension {k : ℕ}
    (hk : (k : WithBot ℕ∞) ≤ kodairaDimension E M) :
    (k : Cardinal) ≤ algebraicDimension E M := by
  obtain ⟨_, _, _, _, h⟩ := (nat_le_kodairaDimension_iff_independent_ratios E M k).mp hk
  simpa only [Cardinal.mk_fin, algebraicDimension] using h.cardinalMk_le_trdeg

theorem kodairaDimension_le_algebraicDimension :
    kodairaDimension E M ≤ ((algebraicDimension E M).toENat : WithBot ℕ∞) := by
  by_cases h : kodairaDimension E M = ⊥
  · rw [h]
    exact bot_le
  obtain ⟨k, _, he⟩ := exists_nat_kodairaDimension E M h
  rw [he]
  exact WithBot.coe_le_coe.mpr ((Cardinal.natCast_le_toENat).mpr
    (nat_le_algebraicDimension_of_le_kodairaDimension E M he.ge))

end ComplexGeometry
