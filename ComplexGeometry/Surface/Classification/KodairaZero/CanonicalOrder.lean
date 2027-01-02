module

import ComplexGeometry.Surface.Classification.KodairaZero.DivisorNumbers
import ComplexGeometry.Surface.Classification.KodairaZero.TorsionRestriction
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Classification.KodairaZero.TopNumbers
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Exclusion of every nonempty pluricanonical divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

include hm hk ha

/-- The same two comparisons rule out a zero of any nonzero section of
any positive canonical power. -/
theorem IsMinimalSurface.obstruction_of_pluricanonical_zero
    {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  rcases hm.irregularity_of_pluricanonical_divisor_or_obstruction hk hu ha hp hz with
    ⟨hq,hp',hb,ι,F,s,hs,hd,hc,hg⟩ | ho
  · right
    rcases top_comparisons_or_line_discrepancy (E := E) (X := X) with ⟨hn,he,_⟩ | ho
    · have hv : 0 < finrank ℂ (canonicalLine E X).sections := by
        have h : 0 < finrank ℂ ((canonicalLine E X).power 1).sections := by
          rw [canonicalLine_sections]
          exact (show 0 < plurigenus E X 1 by omega)
        rwa [power_one] at h
      have := (canonicalLine E X).finiteDimensional_sections
      have := finrank_pos_iff.mp hv
      obtain ⟨v,hv'⟩ := exists_ne (0 : (canonicalLine E X).sections)
      exact (hn (hd.second_excess_of_torsion_restriction hs hu hk.le hv' hm.dimension ha
        (le_trans (by norm_num) hb) hc.isPreconnected hg (by omega))).elim
    exact ho
  exact ho

/-- Positive canonical order follows from the period and top-degree
comparisons, without assuming projectivity or the absolute Noether formula. -/
theorem IsMinimalSurface.canonicalOrder_pos_of_kodairaDimension_zero_or_obstruction :
    0 < canonicalOrder E X ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨m,hp,u,hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp
    (show kodairaDimension E X ≠ ⊥ by simp [hk])
  by_cases hz : ∃ x, u.val x = 0
  · exact .inr (hm.obstruction_of_pluricanonical_zero hk ha hp hu hz)
  exact .inl ((isTorsion_canonicalLine_iff E X).mp ⟨m,hp,u,not_exists.mp hz⟩)

end ComplexGeometry
