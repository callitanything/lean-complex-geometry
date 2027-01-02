module

import ComplexGeometry.Algebra.LinearMap.RankOnePairing
public import ComplexGeometry.Surface.Intersection.Pairing.ChernPairing
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Chern.Lifting
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure

/-!
# Detecting the integral second Betti number and a class of square one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

omit [ConnectedSpace M] in
theorem surjective_surfaceIntegralDuality_firstChern (d : finrank ℂ E = 2)
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (fun A : LineCocycle E M M ↦ surfaceIntegralDuality M d A.firstChern) :=
  (surfaceIntegralDuality M d).surjective.comp (surjective_firstChern E M h₂)

theorem bettiNumber_two_and_square_one (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (h : 0 < canonicalSquare M d)
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B) :
    bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 := by
  let := finite_integralHomology_complex (E := E) (X := M) 2
  let k := surfaceIntegralDuality M d (canonicalLine E M).firstChern
  let B := surfacePairing M d
  have hf := surjective_surfaceIntegralDuality_firstChern d h₂
  have hk : 0 < B k k := by
    unfold canonicalSquare at h
    rwa [intersectionNumber_eq_surfacePairing] at h
  have hp (x y : IntegralHomology M 2) : B k k * B x y = B k x * B k y := by
    obtain ⟨A,rfl⟩ := hf x
    obtain ⟨C,rfl⟩ := hf y
    have hv := he A C
    simp only [canonicalSquare,intersectionNumber_eq_surfacePairing] at hv
    exact hv
  have hs := surfacePairing_symmetric (X := M) d
  have hu := surfacePairing_surjective (X := M) d
  obtain ⟨x,hx⟩ := exists_square_one_of_pairing hs hu hk hp
  obtain ⟨H,rfl⟩ := hf x
  refine ⟨?_,H,?_⟩
  · rw [bettiNumber,← finrank_eq_rank,finrank_eq_one_of_pairing hs hu hk hp]
    simp
  · rw [intersectionNumber_eq_surfacePairing]
    exact hx

end ComplexGeometry
