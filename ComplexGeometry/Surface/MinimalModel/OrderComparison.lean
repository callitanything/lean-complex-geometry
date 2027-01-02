module

import ComplexGeometry.Surface.MinimalModel.Uniqueness
import ComplexGeometry.Surface.MinimalModel.Square
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# Canonical orders of minimal targets and the number of point blowups
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

/-- The order on a minimal target is intrinsic even when uniqueness of
that target has only been established in nonnegative Kodaira dimension. -/
theorem canonicalOrder_eq_canonicalOrder (N : MinimalModel E X) :
    canonicalOrder E M.Space = canonicalOrder E N.Space := by
  by_cases h : kodairaDimension E X = ⊥
  · have hz (P : MinimalModel E X) : canonicalOrder E P.Space = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro ht
      have he := kodairaDimension_eq_zero_of_torsion E P.Space ht
        ((mem_trivialDegrees_iff_order_dvd E P.Space _).mpr (dvd_refl _))
      exact (show (0 : WithBot ℕ∞) ≠ ⊥ by simp) ((P.kodairaDimension_eq.trans he).symm.trans h)
    exact (hz M).trans (hz N).symm
  obtain ⟨φ,_,_⟩ := M.existsUnique_equiv N h
  exact Nat.dvd_antisymm (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.isLocalDiffeomorph x))
    (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.symm.isLocalDiffeomorph x))

variable (hk : kodairaDimension E X = 0)

include hk

theorem canonicalSquare_eq_neg_steps_of_kodairaDimension_zero :
    canonicalSquare X M.finrank = -(M.steps : ℤ) := by
  have he := M.canonicalSquare_eq M.finrank
  rw [M.kodairaDimension_eq] at hk
  have hz := M.minimal.canonicalSquare_eq_zero_of_kodairaDimension_lt_two
    (by simp [hk]) (by simp [hk])
  rw [hz] at he
  omega

theorem minimal_iff_square_zero_of_kodairaDimension_zero :
    IsMinimalSurface E X ↔ canonicalSquare X M.finrank = 0 := by
  rw [M.minimal_iff_steps_eq_zero,M.canonicalSquare_eq_neg_steps_of_kodairaDimension_zero hk]
  omega

end ComplexGeometry.MinimalModel
