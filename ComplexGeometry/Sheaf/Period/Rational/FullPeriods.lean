module

import ComplexGeometry.Algebra.Lattice.Complex.PeriodBasis
import ComplexGeometry.Sheaf.Period.Rational.IntegralComparison
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence

/-!
# Integral periods in maximal first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Module

variable (E : Type*) {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]

theorem exists_independent_integral_periods {n : ℕ} (hb : (n : ℕ∞) ≤ firstBettiNumber X) :
    ∃ x : Fin n → Hs (GX (TopCat.of X) ℤ) 1,
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) := by
  have := moduleFinite_integralHomology_compact E X 1
  have hr : n ≤ finrank ℚ (RationalCohomology X 1) := by
    rw [firstBettiNumber, bettiNumber_eq_finrank_rationalCohomology_compact E X 1] at hb
    exact_mod_cast hb
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hr
  obtain ⟨d,hd,x,hx⟩ := exists_integral_period_family E v
  refine ⟨x, Fintype.linearIndependent_iff.mpr ?_⟩
  intro a ha
  apply realIndependent_rationalToHolomorphic E hv
  simp_rw [hx, smul_comm _ d] at ha
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at ha
  exact ha.resolve_left (Nat.cast_ne_zero.mpr hd.ne')

/-- Choose a full set of periods and complex relations simultaneously.
There is no assumption on algebraic dimension here. -/
theorem exists_full_period_basis [FiniteDimensional ℂ E] {q : ℕ}
    (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (x : Fin (2 * q) → Hs (GX (TopCat.of X) ℤ) 1)
      (b : Basis (Fin (2 * q)) ℝ (Fin q → ℂ)),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) ∧
      ∀ j, (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0 := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  obtain ⟨x,hx⟩ := exists_independent_integral_periods E hb
  let c := Module.finBasisOfFinrankEq ℂ _ hq
  obtain ⟨b,hb⟩ := exists_basis_of_period_relations
    (fun i ↦ integralHolomorphicClass E X 1 (x i))
    (Fintype.linearIndependent_iff.mp hx) c (by simp)
  exact ⟨x,b,hx,hb⟩

end ComplexGeometry
