module

import ComplexGeometry.Analysis.Jet.Transcendence
import ComplexGeometry.LineBundle.Growth.Powers
import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Manifold.Canonical.Ring.Growth
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Upper bounds for the plurigenera from the canonical ring
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Algebra Module Polynomial Radial

open scoped ENat

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The shift by one in the dimension also accounts for the scalar ring. -/
theorem kodairaDimension_le_nat_iff_trdeg (k : ℕ) :
    kodairaDimension E M ≤ (k : WithBot ℕ∞) ↔
      trdeg ℂ (canonicalRing E M) ≤ ((k + 1 : ℕ) : Cardinal) := by
  rw [← Cardinal.toENat_le_natCast]
  unfold kodairaDimension
  dsimp only
  split
  · next h => simp [h]
  · change (↑(Cardinal.toENat (trdeg ℂ (canonicalRing E M)) - 1) : WithBot ℕ∞) ≤
      ↑(k : ℕ∞) ↔ _
    rw [WithBot.coe_le_coe, tsub_le_iff_right, Nat.cast_add, Nat.cast_one]

variable [FiniteDimensional ℂ E]

private theorem canonical_indices_bound {k : ℕ}
    (hk : trdeg ℂ (canonicalRing E M) ≤ ((k + 1 : ℕ) : Cardinal))
    (P : (canonicalLine E M).FramedBall (finrank ℂ E)) (m N : ℕ) (hm : 0 < m) :
    Nat.card (indices MonomialOrder.lex (P.localMap m) N) ≤ (N + 1) ^ k := by
  let β (v) := (canonicalLine E M).factor
    ((canonicalLine E M).indexAt (P.param v)) P.index (P.param v)
  let φ (v) := (aeval (C (β v) * X : ℂ[X])).comp (canonicalRingEval E (P.param v))
  refine indices_bound_of_trdeg MonomialOrder.lex N hm
    (fun s ↦ canonicalTerm m s) φ ?_ hk
  intro v s
  let t : canonicalPower E M m := s
  change (aeval (C (β v) * X : ℂ[X])) (canonicalRingEval E (P.param v)
    (canonicalTerm m t)) = C (P.localMap m s v) * X ^ m
  rw [canonicalRingEval_term, map_mul, aeval_C, map_pow, aeval_X, mul_pow, ← map_pow,
    P.localMap_apply, mul_comm (_ ^ m) (s.val _), map_mul, mul_assoc]
  rfl

variable [CompactSpace M] [T2Space M]

/-- The bound is uniform in every degree, even when the canonical ring
has gaps. No finite generation assumption is needed. -/
theorem plurigenus_bound_of_kodairaDimension_le {k : ℕ}
    (hk : kodairaDimension E M ≤ (k : WithBot ℕ∞)) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ k :=
  (canonicalLine E M).exists_power_bound_of_indices k
    (canonical_indices_bound E M ((kodairaDimension_le_nat_iff_trdeg E M k).mp hk))

theorem kodairaDimension_le_iff_plurigenus_bound (k : ℕ) :
    kodairaDimension E M ≤ (k : WithBot ℕ∞) ↔
      ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ k :=
  ⟨plurigenus_bound_of_kodairaDimension_le E M,
    fun ⟨C, _, h⟩ ↦ kodairaDimension_le_of_plurigenus_bound k C h⟩

/-- The Kodaira dimension is at most the complex dimension. -/
theorem kodairaDimension_le_finrank :
    kodairaDimension E M ≤ (finrank ℂ E : WithBot ℕ∞) :=
  (kodairaDimension_le_iff_plurigenus_bound E M _).mpr
    (canonicalLine E M).exists_finrank_power_bound

end ComplexGeometry
