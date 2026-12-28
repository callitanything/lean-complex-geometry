module

public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Integral duality and Betti numbers

Cap product with the fundamental class gives the integral group used
to define Betti numbers, including its torsion. In particular we can
test whether every class is torsion without using finite generation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Module
open scoped MonoidalCategory

namespace ComplexGeometry

open Singular

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hd : finrank ℝ E = n)

def integralPoincareDuality (p q : ℕ) (h : p + q = n) :
    (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p ≃ₗ[ℤ] IntegralHomology M q :=
  (AddEquiv.ofBijective _
    (o.bijective_singularCapAddHom_fundamentalClass hd integerCoefficients.{0} p q h)).toIntLinearEquiv

include o hd

theorem bettiNumber_eq_rank_dual (p q : ℕ) (h : p + q = n) :
    bettiNumber M q =
      Cardinal.toENat (Module.rank ℤ ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p)) :=
  congrArg Cardinal.toENat (integralPoincareDuality o hd p q h).rank_eq.symm

theorem bettiNumber_eq_zero_iff_dual_torsion (p q : ℕ) (h : p + q = n) :
    bettiNumber M q = 0 ↔
      Module.IsTorsion ℤ ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p) := by
  rw [bettiNumber_eq_rank_dual o hd p q h, Cardinal.toENat_eq_zero,
    Module.rank_eq_zero_iff_isTorsion]

theorem exists_zsmul_eq_zero_of_bettiNumber_eq_zero {p q : ℕ} (h : p + q = n)
    (hb : bettiNumber M q = 0)
    (a : (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p) :
    ∃ k : ℤ, k ≠ 0 ∧ k • a = 0 := by
  have ht := (bettiNumber_eq_zero_iff_dual_torsion o hd p q h).mp hb
  obtain ⟨k,hk⟩ := @ht a
  exact ⟨k.val, nonZeroDivisors.coe_ne_zero k,
    (int_smul_eq_zsmul ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p).isModule k.val a).symm.trans hk⟩

/-- The top cohomology is free on the components by integral duality. -/
theorem free_top_cohomology :
    Module.Free ℤ ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n) :=
  Module.Free.of_equiv (integralPoincareDuality o hd n 0 (Nat.add_zero n)).symm

theorem top_cohomology_eq_zero_of_torsion
    {a : (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n}
    (ht : ∃ k : ℤ, k ≠ 0 ∧ k • a = 0) : a = 0 := by
  let := free_top_cohomology o hd
  obtain ⟨k,hk,h⟩ := ht
  have hh := (int_smul_eq_zsmul ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n).isModule k a).trans h
  exact (smul_eq_zero.mp hh).resolve_left hk

/-- Pulling back to the top degree kills each class if the complementary
Betti number of the target space vanishes. -/
theorem top_pullback_eq_zero_of_bettiNumber_eq_zero
    {N D : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [ChartedSpace D N]
    {p q : ℕ} (oN : HomologicalOrientation N D p) (hp : finrank ℝ D = p)
    (h : p + q = n) (hb : bettiNumber M q = 0) (f : C(N,M))
    (a : (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) p a = 0 := by
  apply top_cohomology_eq_zero_of_torsion oN hp
  obtain ⟨k,hk,hz⟩ := exists_zsmul_eq_zero_of_bettiNumber_eq_zero o hd h hb a
  exact ⟨k, hk, by rw [← map_zsmul, hz, map_zero]⟩

end ComplexGeometry
