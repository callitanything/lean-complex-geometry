module

public import ComplexGeometry.Surface.Fibration.Ramification.Fiber
import ComplexGeometry.Surface.Fibration.Intersection.WeightedRadical
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# When a fiber contributes no numerical correction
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
  (d : finrank ℂ E = 2) {κ : Type*} {K : LineCocycle E X κ} (hK : K.IsNefOnCurves d)

include hK

theorem fiberRamification_nonneg (b : B) :
    0 ≤ K.intersectionNumber d (fiberRamificationLine hp hs b) -
      (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) :=
  sub_nonneg.mpr ((fiberRamification_square_nonpos hp hs b d).trans
    (hK.intersection_nonneg (compact_fiberRamificationSection hp hs b).dense))

/-- A connected fiber of nonzero degree contributes zero exactly
when the fiber is reduced. The condition includes multiple fibers. -/
theorem fiberRamification_eq_zero_iff (b : B) (hc : IsConnected (p ⁻¹' {b}))
    (hk : K.intersectionNumber d ((line (point b)).pullback hp) ≠ 0) :
    K.intersectionNumber d (fiberRamificationLine hp hs b) -
      (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) = 0 ↔
        ∀ x, (fiberRamificationSection hp hs b).val x ≠ 0 := by
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  let := D.finite.fintype
  constructor
  · intro h
    have hp₀ := hK.intersection_nonneg (compact_fiberRamificationSection hp hs b).dense
    have hs₀ := fiberRamification_square_nonpos hp hs b d
    have he : D.ramificationWeight = 0 := by
      apply D.weighted_eq_zero_of_two_degrees d
        (IsCompactDivisor.connected_fiber_support hp b hc)
        (D.component_degree_fiber hp b d) K
      · rwa [IsCompactDivisor.degree_eq_intersectionNumber]
      · rw [IsCompactDivisor.degree_eq_intersectionNumber]
        change (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) = 0
        omega
      · rw [IsCompactDivisor.degree_eq_intersectionNumber]
        change K.intersectionNumber d (fiberRamificationLine hp hs b) = 0
        omega
    exact fun x hx ↦ (D.exists_zero_weighted_iff D.ramificationWeight).mp ⟨x,hx⟩ he
  · intro h
    have ht : (fiberRamificationLine hp hs b).IsTrivial :=
      ⟨fiberRamificationSection hp hs b,h⟩
    simp [intersectionNumber,ht.eulerClass_eq_zero]

end ComplexGeometry
