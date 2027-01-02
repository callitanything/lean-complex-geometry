module

import ComplexGeometry.Surface.Fibration.Irregular.MaximalExponent
import ComplexGeometry.Surface.Fibration.Irregular.DegreeZeroTwist
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree

/-!
# Excluding a genus-one base by the top cohomology comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

include ha h hk hp hs hz hq

/-- The test at degree two suffices. Singular fibers and disconnected fibers
are allowed. -/
theorem second_excess_of_genus_one_base (hg : curveGenus C = 1) :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨b⟩ : Nonempty C := inferInstance
  let K := canonicalLine E X
  let F := (line (point b)).pullback hp
  have hfk : 0 < F.intersectionNumber d K := by
    rw [intersectionNumber_comm]
    exact canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b
  rcases degree_zero_twist_or_excess ha h hk hp hs hz hq hg (le_refl 2) with
    ⟨P, hP, s, ht⟩ | he
  · let L := (P.pullback hp).tensor (K.power (2 : ℕ))
    have hm : ∀ {j : Type} (R : LineCocycle E X j),
        L.intersectionNumber d R = 2 * K.intersectionNumber d R := by
      intro j R
      unfold L
      rw [intersectionNumber_tensor_left, intersectionNumber_power_left,
        intersectionNumber_pullback_of_degree hp b, hP, zero_mul, zero_add, Nat.cast_ofNat]
    have hfl : 0 < F.intersectionNumber d L := by
      rw [intersectionNumber_comm, hm, intersectionNumber_comm d K F]
      exact mul_pos (by decide) hfk
    have hkl : K.intersectionNumber d L = 0 := by
      rw [intersectionNumber_comm, hm, show K.intersectionNumber d K = 0 from hz, mul_zero]
    apply second_excess_of_effective_shift ha h hk hp hs b hz hq.le hg.ge hfk hfl hkl _ ht
    · rw [hm, hkl, mul_zero]
    · intro R hr
      rw [hm, hr, mul_zero]
  exact he

end ComplexGeometry
