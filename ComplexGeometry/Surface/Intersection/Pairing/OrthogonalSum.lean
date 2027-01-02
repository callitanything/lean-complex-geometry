module

import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Self-intersection of a sum of pairwise orthogonal divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (d : finrank ℂ E = 2)
  {J : Type*} [Fintype J] {ι : J → Type*} (L : ∀ j, LineCocycle E X (ι j))

theorem intersectionNumber_weightedTensor_self (m : J → ℕ)
    (ho : ∀ i j, i ≠ j → (L i).intersectionNumber d (L j) = 0) :
    (weightedTensor L m).intersectionNumber d (weightedTensor L m) =
      ∑ j, (m j : ℤ) ^ 2 * (L j).intersectionNumber d (L j) := by
  classical
  rw [intersectionNumber_weightedTensor_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [intersectionNumber_weightedTensor_right, Finset.sum_eq_single i, sq, mul_assoc]
  · intro j _ hj
    rw [ho i j (Ne.symm hj), mul_zero]
  · simp

end ComplexGeometry.LineCocycle
