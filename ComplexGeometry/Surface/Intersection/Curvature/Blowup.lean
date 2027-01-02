module

public import ComplexGeometry.Surface.Intersection.Curvature.ExceptionalClasses
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownLength
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Computing the pairings after blowing up points
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open RiemannSphere PointBlowup LineCocycle
open scoped RiemannSphere

variable [T2Space M] (e : E ≃L[ℂ] ℂ × ℂ) (p : M)
  (q : PointBlowup e p)

open Module

variable [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℂ E] [CompactSpace M] [ConnectedSpace M] in
theorem preserved (n : ℕ) [Subsingleton (holomorphicCohomology E M n)] :
    Subsingleton (holomorphicCohomology E (PointBlowup e p) n) := by
  let l := moduleCohomologyEquiv n (trivialModuleIso E M)
  let l' := moduleCohomologyEquiv n (trivialModuleIso E (PointBlowup e p))
  let g : holomorphicCohomology E M n ≃ₗ[ℂ] holomorphicCohomology E (PointBlowup e p) n :=
    (l.symm.trans (PointBlowup.cohomologyEquiv e p (trivial E M) n)).trans l'
  exact g.symm.injective.subsingleton

omit [FiniteDimensional ℂ E] [ConnectedSpace M] in
theorem increment :
    finrank ℤ (IntegralHomology (PointBlowup e p) 2) = finrank ℤ (IntegralHomology M 2) + 1 := by
  have hl := (IsBlowdownSequence.one (isPointBlowdown e p)).length_eq
  rwa [bettiNumber_toNat,bettiNumber_toNat] at hl

variable {ι κ : Type} (L : LineCocycle E M ι) (K : LineCocycle E M κ)

abbrev up := (L.pullback (contMDiff_blowdown e p)).pullback (contMDiff_blowdown e q)

omit [ConnectedSpace M] in
theorem up_first :
    (up e p q L).intersectionNumber (finrank_eq_two e) (firstMinus e p q) = 0 := by
  rw [up,firstMinus,intersectionNumber_pullback,intersectionNumber_power_right,
    intersectionNumber_pullback_exceptional,mul_zero]

omit [ConnectedSpace M] in
theorem up_second :
    (up e p q L).intersectionNumber (finrank_eq_two e) (secondMinus e p q) = 0 := by
  rw [up,secondMinus,intersectionNumber_power_right,intersectionNumber_pullback_exceptional,mul_zero]

omit [ConnectedSpace M] in
theorem up_pair :
    (up e p q L).intersectionNumber (finrank_eq_two e) (up e p q K) =
      L.intersectionNumber (finrank_eq_two e) K := by
  rw [up,up,intersectionNumber_pullback,intersectionNumber_pullback]

omit [ConnectedSpace M] in
theorem first_square :
    (firstMinus e p q).intersectionNumber (finrank_eq_two e) (firstMinus e p q) = -1 := by
  rw [firstMinus,intersectionNumber_pullback,intersectionNumber_power_left,
    intersectionNumber_power_right,intersectionNumber_exceptional_self]
  norm_num

omit [ConnectedSpace M] in
theorem second_square :
    (secondMinus e p q).intersectionNumber (finrank_eq_two e) (secondMinus e p q) = -1 := by
  rw [secondMinus,intersectionNumber_power_left,intersectionNumber_power_right,
    intersectionNumber_exceptional_self]
  norm_num

omit [ConnectedSpace M] in
theorem mixed_square :
    (firstMinus e p q).intersectionNumber (finrank_eq_two e) (secondMinus e p q) = 0 := by
  rw [secondMinus,intersectionNumber_power_right,firstMinus,intersectionNumber_pullback_exceptional,
    mul_zero]

end ComplexGeometry.SurfaceAnalysis.Curvature
