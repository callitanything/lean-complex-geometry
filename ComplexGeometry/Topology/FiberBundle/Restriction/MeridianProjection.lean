module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic

/-!
# Detecting a nonzero projected rational meridian by an integral period
-/

public section

open Filter Function Set
open scoped Topology
open scoped TensorProduct

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem IntegralHomology.toRational_ne_zero_of_period {n : ℕ}
    (L : IntegralHomology X n →ₗ[ℤ] ℤ) {z : IntegralHomology X n} (hz : L z ≠ 0) :
    IntegralHomology.toRational X n z ≠ 0 := by
  intro hzero
  have ht : (1 ⊗ₜ[ℤ] z : ℚ ⊗[ℤ] IntegralHomology X n) = 0 := by
    apply (rationalHomologyEquiv X n).injective
    change rationalHomologyEquiv X n (1 ⊗ₜ[ℤ] z) = rationalHomologyEquiv X n 0
    rw [map_zero]
    exact hzero
  let l : IntegralHomology X n →ₗ[ℤ] ℚ := (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp L
  have hv := congrArg (l.liftBaseChange ℚ) ht
  have hc : (L z : ℚ) = 0 := by simpa [l] using hv
  exact hz (Int.cast_eq_zero.mp hc)

theorem UpperDisc.map_meridian (p : C(X, Y)) (j : C(UpperDisc.disc, X)) :
    FirstHomology.map p (UpperDisc.meridian j) = UpperDisc.meridian (p.comp j) := by
  change FirstHomology.map p (hurewicz (j (UpperDisc.proj UpperDisc.start))
    (FundamentalGroup.map j (UpperDisc.proj UpperDisc.start) UpperDisc.generator)).toAdd = _
  rw [hurewicz_map]
  rfl

theorem UpperDisc.map_meridian_ne_zero_of_period (p : C(X, Y)) (j : C(UpperDisc.disc, X))
    (L : FirstHomology Y →ₗ[ℤ] ℤ) (h : L (UpperDisc.meridian (p.comp j)) ≠ 0) :
    RationalHomology.map p 1 (IntegralHomology.toRational X 1 (UpperDisc.meridian j)) ≠ 0 := by
  rw [← IntegralHomology.toRational_map, IntegralHomology.map_one, UpperDisc.map_meridian]
  exact IntegralHomology.toRational_ne_zero_of_period L h

end ComplexGeometry
