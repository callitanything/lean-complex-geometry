module

import ComplexGeometry.Algebra.AlternatingForm.NonrealMinors
import ComplexGeometry.Sheaf.Period.Rational.RelationCoefficients
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
public import ComplexGeometry.Sheaf.Period.Rational.LatticeClass
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Three independent integral periods and a nonreal relation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

theorem exists_three_periods_nonzero_area
    (hb : (3 : ℕ∞) ≤ firstBettiNumber X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) < 3) :
    ∃ (u : Fin 3 → Hs (GX (TopCat.of X) ℤ) 1) (φ : (Fin 3 → ℤ) →+ ℂ),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (u i)) ∧
      constantHolomorphicClass E X φ 1 (integralTupleClass u) = 0 ∧
      ∃ i j, (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0 := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  obtain ⟨u,hu⟩ := exists_independent_integral_periods E (n := 3) (by simpa using hb)
  let v (i : Fin 3) := integralHolomorphicClass E X 1 (u i)
  have hn : ¬ LinearIndependent ℂ v := by
    intro h
    exact hq.not_ge ((Fintype.card_fin 3) ▸ h.fintype_card_le_finrank)
  obtain ⟨w,hw,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hne : w ≠ 0 := fun h ↦ hk (congrFun h k)
  obtain ⟨i,j,hij⟩ := exists_nonzero_area_of_relation hu hne hw
  refine ⟨u,periodWeights w,hu,vanishing_periodWeights u hw,i,j,?_⟩
  simpa only [periodWeights_single] using hij

end ComplexGeometry
