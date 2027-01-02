module

import ComplexGeometry.LineBundle.Meromorphic.TorsionDifference
import ComplexGeometry.Divisor.Restriction.PeriodObstruction
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Cohomology.ChernEuler
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact

/-!
# A torsion obstruction from a connected divisor of irregularity one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections} (ha : algebraicDimension E X = 0)
  (hb : 3 ≤ firstBettiNumber X)
  (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
  (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)

include ha hb hs hc hd

/-- The estimate is independent of Serre duality and of a vanishing
theorem for cohomology above the dimension of the ambient manifold. -/
theorem exists_torsion_obstruction {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      finrank ℂ A.sections = 0 ∧ Subsingleton (A.Hom (canonicalLine E X)) ∧
      Subsingleton ((F.homLine A).Hom (canonicalLine E X)) ∧
      1 ≤ finrank ℂ (A.cohomology 1) + finrank ℂ ((F.homLine A).cohomology 2) := by
  have hb' : ((2 * finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℕ) : ℕ∞) <
      firstBettiNumber X := by
    rw [hd]
    exact lt_of_lt_of_le (by norm_num) hb
  obtain ⟨A,hA,ho,_,he⟩ := exists_torsion_divisor_inequality s hs hc hb' (n := 2) (by decide)
  have ht : A.IsTorsion := ⟨2,by decide,(A.isTrivial_natPower_iff 2).mpr (dvd_of_eq ho)⟩
  have hn : ¬ A.IsTrivial := by rw [isTrivial_iff_orderOf_eq_one,ho]; decide
  rw [hd] at he
  exact ⟨A,hA,ho,by rw [ht.sections_eq_bot hn,finrank_bot],
    subsingleton_hom_of_torsion ha ht hn hu,
    subsingleton_hom_from_twist_of_torsion ha ht hn hs hu,he⟩

/-- If the Euler characteristic is nonnegative, the obstruction appears
in degree two or above. Only the untwisted torsion line occurs above two. -/
theorem exists_higher_obstruction (hχ : 0 ≤ structureEulerChar E X)
    {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) := by
  obtain ⟨A,hA,ho,h₀,hK,hF,h⟩ := exists_torsion_obstruction ha hb hs hc hd hu
  by_cases h₂ : 0 < finrank ℂ ((F.homLine A).cohomology 2)
  · exact .inl ⟨_,_,hF,h₂⟩
  by_cases hq : ∀ q, 3 ≤ q → Subsingleton (A.cohomology q)
  · have he := A.holomorphicEulerChar_three_terms hq
    rw [holomorphicEulerChar_eq_of_firstChern_eq_zero hA,h₀] at he
    exact .inl ⟨_,_,hK,by omega⟩
  · push Not at hq
    obtain ⟨q,hq,hq'⟩ := hq
    exact .inr ⟨A,hA,ho,q,hq,hq'⟩

end ComplexGeometry.LineCocycle
