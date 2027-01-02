module

import ComplexGeometry.Surface.Intersection.Pairing.NumericalChernTorsion
import ComplexGeometry.LineBundle.Exponential.ChernTorsionLog
import ComplexGeometry.Surface.AlgebraicDimension.One.FiberGenus
import ComplexGeometry.Curve.Divisor.Section.EffectivePullback
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection

/-!
# Torsion of a full fiber class in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1) (hc : ∀ y, IsConnected (p ⁻¹' {y}))
  (d : finrank ℂ E = 2) (h₂ : Subsingleton (holomorphicCohomology E X 2))

include ha hc d h₂

/-- This statement concerns the full fiber, including its multiplicities. -/
theorem exists_nsmul_firstChern_fiber_eq_zero :
    ∃ n : ℕ, 0 < n ∧ n • ((line (point b)).pullback hp).firstChern = 0 := by
  apply exists_nsmul_firstChern_eq_zero_of_intersection_zero d _ h₂
  intro L
  have h := degree_fiber_eq_zero_of_algebraicDimension_le_one hp b ha hc d L
  rw [IsCompactDivisor.degree_eq_intersectionNumber,intersectionNumber_comm] at h
  exact h

/-- A positive multiple of the fiber is the exponential of a nonzero class. -/
theorem exists_ne_zero_exponential_fiber :
    ∃ (n : ℕ) (β : holomorphicCohomology E X 1), 0 < n ∧ β ≠ 0 ∧
      PicardGroup.exponentialClass β = ((line (point b)).pullback hp).picardClass ^ n := by
  have hs : Surjective p := fun y ↦ (hc y).nonempty
  have hi := PicardGroup.not_isOfFinOrder_pullback_point hp hs b
  rw [PicardGroup.pullback_picardClass] at hi
  obtain ⟨n,hn,h⟩ := exists_nsmul_firstChern_fiber_eq_zero hp b ha hc d h₂
  obtain ⟨β,hβ,hβ'⟩ := exists_ne_zero_exponential_of_nsmul_firstChern _ hi hn h
  exact ⟨n,β,hn,hβ,hβ'⟩

end ComplexGeometry
