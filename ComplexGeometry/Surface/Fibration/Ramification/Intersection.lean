module

public import ComplexGeometry.Surface.Fibration.Ramification.Divisor
import ComplexGeometry.Surface.Intersection.Pairing.OrthogonalSum
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor

/-!
# Intersection numbers of the repeated parts of fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] (d : finrank ℂ E = 2)

theorem fiberRamification_intersection_of_ne {b c : B} (h : b ≠ c) :
    (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs c) = 0 := by
  have he : commonZeros (fiberRamificationSection hp hs c) (fiberRamificationSection hp hs b) = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h
      ((fiberRamificationSection_support hp hs b x hx.2).symm.trans
        (fiberRamificationSection_support hp hs c x hx.1))
  let D := compact_fiberRamificationSection hp hs c
  rw [← D.degree_eq_intersectionNumber]
  exact (D.degree_eq_zero_iff d (he ▸ finite_empty)).mpr he

theorem verticalRamification_square_nonpos :
    (verticalRamificationLine hp hs S).intersectionNumber d
      (verticalRamificationLine hp hs S) ≤ 0 := by
  rw [verticalRamificationLine, intersectionNumber_weightedTensor_self d _ _ (fun b c h ↦
    fiberRamification_intersection_of_ne hp hs d (fun e ↦ h (Subtype.ext e)))]
  exact Finset.sum_nonpos fun b _ ↦
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (fiberRamification_square_nonpos hp hs b.val d)

theorem verticalRamification_intersection_pullback {κ : Type*} (A : LineCocycle ℂ B κ) :
    (A.pullback hp).intersectionNumber d (verticalRamificationLine hp hs S) = 0 := by
  rw [verticalRamificationLine, intersectionNumber_weightedTensor_right]
  apply Finset.sum_eq_zero
  intro b _
  have he := (compact_fiberRamificationSection hp hs b.val).degree_pullback_of_constant
    hp b.val A d (fiberRamificationSection_support hp hs b.val)
  rw [IsCompactDivisor.degree_eq_intersectionNumber] at he
  rw [he, mul_zero]

end ComplexGeometry
