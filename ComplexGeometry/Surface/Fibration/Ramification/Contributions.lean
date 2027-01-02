module

import ComplexGeometry.Surface.Fibration.Ramification.Intersection
import ComplexGeometry.Surface.Fibration.Ramification.ZeroContribution
public import ComplexGeometry.Surface.Fibration.Ramification.Divisor
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Intersection.Pairing.OrthogonalSum
import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor

/-!
# Summing the numerical correction over critical values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) [T2Space X]
  (S : Set B) [Fintype S] (d : finrank ℂ E = 2) {κ : Type*} {K : LineCocycle E X κ} (hK : K.IsNefOnCurves d)

theorem verticalRamification_contribution (K : LineCocycle E X κ) :
    K.intersectionNumber d (verticalRamificationLine hp hs S) -
      (verticalRamificationLine hp hs S).intersectionNumber d (verticalRamificationLine hp hs S) =
      ∑ b : S, (K.intersectionNumber d (fiberRamificationLine hp hs b.val) -
        (fiberRamificationLine hp hs b.val).intersectionNumber d (fiberRamificationLine hp hs b.val)) := by
  rw [verticalRamificationLine, intersectionNumber_weightedTensor_right,
    intersectionNumber_weightedTensor_self d _ _ (fun b c h ↦
      fiberRamification_intersection_of_ne hp hs d (fun e ↦ h (Subtype.ext e)))]
  simp only [Nat.cast_one, one_mul, one_pow, Finset.sum_sub_distrib]

include hK

theorem verticalRamification_nonneg :
    0 ≤ K.intersectionNumber d (verticalRamificationLine hp hs S) -
      (verticalRamificationLine hp hs S).intersectionNumber d (verticalRamificationLine hp hs S) := by
  rw [verticalRamification_contribution]
  exact Finset.sum_nonneg fun b _ ↦ fiberRamification_nonneg hp hs d hK b.val

theorem verticalRamification_eq_zero_iff (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (hk : ∀ b, K.intersectionNumber d ((line (point b)).pullback hp) ≠ 0) :
    K.intersectionNumber d (verticalRamificationLine hp hs S) -
      (verticalRamificationLine hp hs S).intersectionNumber d (verticalRamificationLine hp hs S) = 0 ↔
        ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0 := by
  constructor
  · intro h x
    rw [verticalRamification_contribution] at h
    have he := (Finset.sum_eq_zero_iff_of_nonneg fun (b : S) _ ↦
      fiberRamification_nonneg hp hs d hK b.val).mp h
    rw [verticalRamificationSection_apply]
    exact Finset.prod_ne_zero_iff.mpr fun b hb ↦
      (fiberRamification_eq_zero_iff hp hs d hK b.val (hc _) (hk _)).mp (he b hb) x
  · intro h
    have ht : (verticalRamificationLine hp hs S).IsTrivial :=
      ⟨verticalRamificationSection hp hs S,h⟩
    simp [intersectionNumber,ht.eulerClass_eq_zero]

end ComplexGeometry
