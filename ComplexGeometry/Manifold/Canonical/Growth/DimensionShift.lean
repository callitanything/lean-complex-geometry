module

public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# The lower comparison with the transcendence degree of the canonical ring
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Algebra

open scoped ENat

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem nat_le_kodairaDimension_iff_trdeg (k : ℕ) :
    (k : WithBot ℕ∞) ≤ kodairaDimension E M ↔
      ((k + 1 : ℕ) : Cardinal) ≤ trdeg ℂ (canonicalRing E M) := by
  rw [← Cardinal.natCast_le_toENat]
  unfold kodairaDimension
  dsimp only
  generalize Cardinal.toENat (trdeg ℂ (canonicalRing E M)) = n
  cases n using ENat.recTopCoe with
  | top => simp
  | coe n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (by simp)]
      change (↑(k : ℕ∞) : WithBot ℕ∞) ≤ ↑((↑(n + 1) : ℕ∞) - 1) ↔ _
      rw [WithBot.coe_le_coe]
      simp

end ComplexGeometry
