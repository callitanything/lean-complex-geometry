module

import ComplexGeometry.Surface.Intersection.NegativePower
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Intersection.MemberEstimate
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
import ComplexGeometry.LineBundle.Picard.TorsionLocalExtension

/-!
# Twists of pluricanonical bundles over a curve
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

omit [ConnectedSpace C] [CompactSpace C] in
theorem first_canonical_power_zero_or_excess {m : ℕ} (hm : 2 ≤ m) :
    finrank ℂ (((canonicalLine E X).power m).cohomology 1) = 0 ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨b⟩ : Nonempty C := inferInstance
  have hf := canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b
  let K := canonicalLine E X
  let J := K.power m
  have hu : finrank ℂ (J.homLine K).sections = 0 := by
    apply (isNefOnCurves_fiber hp hs b d).finrank_zero_of_neg
    rw [intersectionNumber_homLine_right,show J = K.power m from rfl,
      intersectionNumber_power_right,intersectionNumber_comm d _ K]
    exact sub_neg.mpr (by simpa only [one_mul] using
      (mul_lt_mul_of_pos_right (show (1 : ℤ) < m by omega) hf))
  by_cases he : 0 < finrank ℂ (J.cohomology 2)
  · exact Or.inr (exists_centered_second_excess (hu.trans_lt he))
  have hl : finrank ℂ J.sections = 0 :=
    (kodairaDimension_eq_bot_iff E X).mp hk m (by omega)
  have hh := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha J
  rw [hl,hq] at hh
  simp only [J,K,intersectionNumber_power_left,intersectionNumber_power_right,
    show (canonicalLine E X).intersectionNumber d (canonicalLine E X) = 0 from hz,mul_zero] at hh
  left
  unfold J K at he
  omega

end ComplexGeometry
