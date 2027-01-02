module

import ComplexGeometry.Surface.Classification.KodairaZero.TorsionMaps
import ComplexGeometry.Divisor.Restriction.PeriodObstruction
import ComplexGeometry.Surface.Intersection.Pairing.Torsion
import ComplexGeometry.Surface.Intersection.NegativePower
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Restriction to a divisor of irregularity one in Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hk : kodairaDimension E X ≤ 0)
  {v : (canonicalLine E X).sections} (hv : v ≠ 0)
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
  (hb : 3 ≤ firstBettiNumber X)
  (hc : IsPreconnected {x | s.val x = 0})
  (hg : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
  (hχ : finrank ℂ (holomorphicCohomology E X 1) ≤
    1 + finrank ℂ (holomorphicCohomology E X 2))

include d ha hb hc hg hχ hs hu hd hk hv

/-- A nontrivial line of order two becomes trivial on the subdivisor.
Its first cohomology and the top cohomology of its negative twist cannot
both vanish. The three-term Riemann–Roch formula needs no higher vanishing. -/
theorem LineCocycle.DividesSection.second_excess_of_torsion_restriction :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  have hb' : ((2 * finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℕ) : ℕ∞) <
      firstBettiNumber X := by
    rw [hg]
    exact lt_of_lt_of_le (by norm_num) hb
  obtain ⟨A,_,ho,_,he⟩ := exists_torsion_divisor_inequality s hs hc hb' (n := 2) (by decide)
  have ht : A.IsTorsion := ⟨2,by decide,(A.isTrivial_natPower_iff 2).mpr (dvd_of_eq ho)⟩
  have hn : ¬ A.IsTrivial := by rw [isTrivial_iff_orderOf_eq_one,ho]; decide
  obtain ⟨hK,hF⟩ := hd.subsingleton_torsion_maps hs hu hk hv ht hn
  rw [hg] at he
  by_cases h₂ : 0 < finrank ℂ ((F.homLine A).cohomology 2)
  · apply exists_centered_second_excess (L := F.homLine A)
    rwa [finrank_zero_of_subsingleton]
  have hr := ht.three_terms_power d ha 1
  rw [power_one, ht.sections_eq_bot hn, finrank_bot] at hr
  apply exists_centered_second_excess (L := A)
  rw [finrank_zero_of_subsingleton]
  omega

end ComplexGeometry
