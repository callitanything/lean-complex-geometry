module

import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.Adjoint.Sections
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# Numerical properties of twists by a torsion line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι}

omit [ConnectedSpace M] in
theorem IsTorsion.intersectionNumber_right_eq_zero (h : L.IsTorsion) (d : finrank ℂ E = 2)
    {κ : Type*} (P : LineCocycle E M κ) :
    P.intersectionNumber d L = 0 := by
  obtain ⟨n,hn,ht⟩ := h
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
  rw [mul_zero,← intersectionNumber_power_right]
  simp [intersectionNumber,ht.eulerClass_eq_zero]

theorem IsTorsion.three_terms_power (h : L.IsTorsion) (d : finrank ℂ E = 2)
    (ha : algebraicDimension E M = 2) (i : ℤ) :
    ((finrank ℂ (L.power i).sections : ℤ) - finrank ℂ ((L.power i).cohomology 1) +
      finrank ℂ ((L.power i).cohomology 2)) =
      (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) := by
  have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha (L.power i)
  rw [intersectionNumber_power_right,intersectionNumber_power_right,
    h.intersectionNumber_right_eq_zero,h.intersectionNumber_right_eq_zero] at hr
  omega

theorem IsTorsion.second_vanishes_or_excess {κ : Type*} {P : LineCocycle E M κ}
    (h : L.IsTorsion) (hp : P.IsNefOnCurves d)
    (hk : (canonicalLine E M).intersectionNumber d P < 0) (i : ℤ) :
    finrank ℂ ((L.power i).cohomology 2) = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hv : finrank ℂ ((L.power i).cohomology 2) = 0
  · exact Or.inl hv
  right
  have hd : 0 ≤ P.intersectionNumber d (L.power i) := by
    rw [intersectionNumber_power_right,h.intersectionNumber_right_eq_zero,mul_zero]
  apply exists_centered_second_excess (L := L.power i)
  rw [hp.finrank_hom_canonical_zero_of_nonneg hk hd]
  exact Nat.pos_of_ne_zero hv

end ComplexGeometry.LineCocycle
