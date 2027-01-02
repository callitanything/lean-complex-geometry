module

import ComplexGeometry.Sheaf.Period.Rational.IntegralComparison
import ComplexGeometry.Sheaf.Period.EllipticCurve.PeriodObstruction
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence
import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic

/-!
# Rational pairs have independent holomorphic images in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X] [T2Space X]
  (ha : algebraicDimension E X = 0)

include ha

/-- A nonreal proportionality of two rational periods is impossible unless
both vanish. The same positive integer clears both denominators. -/
theorem rational_periods_eq_zero_of_im_ne_zero {τ : ℂ} (hτ : τ.im ≠ 0)
    {x y : RationalCohomology X 1}
    (hxy : τ • rationalToHolomorphic E X 1 x = rationalToHolomorphic E X 1 y) :
    x = 0 ∧ y = 0 := by
  have := moduleFinite_integralHomology_compact E X 1
  obtain ⟨n,hn,v,hv⟩ := exists_integral_period_family E ![x,y]
  have hx := hv 0
  have hy := hv 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hx hy
  have he : τ • integralHolomorphicClass E X 1 (v 0) = integralHolomorphicClass E X 1 (v 1) := by
    rw [hx, hy, smul_comm, hxy]
  obtain ⟨hx',hy'⟩ := integral_periods_eq_zero_of_im_ne_zero ha hτ he
  rw [hx', map_zero] at hx
  rw [hy', map_zero] at hy
  have hz (w : RationalCohomology X 1) (h : 0 = n • rationalToHolomorphic E X 1 w) :
      w = 0 := by
    apply injective_rationalToHolomorphic_one E X
    rw [map_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, eq_comm, smul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  exact ⟨hz x hx, hz y hy⟩

/-- This strengthens real independence for pairs. It makes no assertion
of complex independence for three or more rational classes. -/
theorem linearIndependent_pair_rationalToHolomorphic {v : Fin 2 → RationalCohomology X 1}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℂ (rationalToHolomorphic E X 1 ∘ v) := by
  rw [linearIndependent_fin2]
  constructor
  · exact (map_ne_zero_iff _ (injective_rationalToHolomorphic_one E X)).mpr (hv.ne_zero 1)
  · intro τ h
    simp only [comp_apply] at h
    by_cases hτ : τ.im = 0
    · have he : (τ.re : ℂ) = τ := by apply Complex.ext <;> simp [hτ]
      have hn := realIndependent_rationalToHolomorphic E hv ![(-1 : ℝ),τ.re]
        (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he, h]
          simp) 0
      norm_num at hn
    exact hv.ne_zero 1 (rational_periods_eq_zero_of_im_ne_zero ha hτ h).1

end ComplexGeometry
