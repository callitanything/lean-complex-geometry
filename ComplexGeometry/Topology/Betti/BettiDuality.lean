module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold

/-!
# Poincaré symmetry of the integral Betti numbers
-/

public section

open TauCeti CategoryTheory AlgebraicTopology Module
open scoped ENat

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

theorem bettiNumber_finiteCW (X : Type) [TopologicalSpace X] [FiniteCWType X] (i : ℕ) :
    bettiNumber X i = (finrank ℚ (RationalHomology X i) : ℕ∞) := by
  have : FiniteDimensional ℚ (RationalHomology X i) :=
    finite_singularHomology_of_finiteCWType X (ModuleCat.of ℚ ℚ) i
  exact bettiNumber_eq_finrank_rational X i

theorem bettiNumber_ne_top_of_finiteCW (X : Type) [TopologicalSpace X] [FiniteCWType X] (i : ℕ) :
    bettiNumber X i ≠ ⊤ := by
  rw [bettiNumber_finiteCW]
  exact ENat.natCast_ne_top _

variable [CompactSpace M]

include o hn

theorem finrank_rationalHomology_dual {p q : ℕ} (h : p + q = n) :
    finrank ℚ (RationalHomology M p) = finrank ℚ (RationalHomology M q) := by
  have e := LinearEquiv.ofBijective _
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  exact ((TopCat.of M).finrank_singularCohomology (k := ℚ) p).symm.trans e.finrank_eq

/-- Duality for the extended integral ranks, with no finiteness assumption. -/
theorem bettiNumber_dual {p q : ℕ} (h : p + q = n) :
    bettiNumber M p = bettiNumber M q := by
  have e := LinearEquiv.ofBijective _
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  have he : Module.Finite ℚ (RationalHomology M p) ↔ Module.Finite ℚ (RationalHomology M q) :=
    ((TopCat.of M).finite_singularCohomology_iff (k := ℚ) p).symm.trans (Module.Finite.equiv_iff e)
  by_cases hp : Module.Finite ℚ (RationalHomology M p)
  · have := he.mp hp
    rw [bettiNumber_eq_finrank_rational, bettiNumber_eq_finrank_rational,
      finrank_rationalHomology_dual o hn h]
  · rw [bettiNumber_eq_rank_rational, bettiNumber_eq_rank_rational]
    have hq := mt he.mpr hp
    exact (Cardinal.toENat_eq_top.mpr (not_lt.mp (mt Module.rank_lt_aleph0_iff.mp hp))).trans
      (Cardinal.toENat_eq_top.mpr (not_lt.mp (mt Module.rank_lt_aleph0_iff.mp hq))).symm

theorem even_bettiNumber_middle [FiniteCWType M] {p : ℕ} (hp : Odd p) (h : p + p = n) :
    Even (bettiNumber M p) := by
  rw [bettiNumber_finiteCW]
  exact (o.even_finrank_singularHomology_of_odd hn ℚ (by norm_num) hp h).map
    (Nat.castRingHom ℕ∞)

end ComplexGeometry
