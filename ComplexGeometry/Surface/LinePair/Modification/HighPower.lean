module

public import ComplexGeometry.Surface.LinePair.Modification.Transform
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Vanishing for high powers and both adjoint lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable (h : finrank ℂ E = 2) (L : LineCocycle E X ι) (ha : algebraicDimension E X = 0)

include ha in
theorem empty_positive_square (hsq : 0 < L.intersectionNumber h L) : Subsingleton L.sections := by
  refine ⟨fun s t ↦ ?_⟩
  have hz : ∀ r : L.sections, r = 0 := fun r ↦ by_contra fun hn ↦
    hsq.not_ge (selfIntersection_nonpos_of_algebraicDimension_zero h ha hn)
  exact (hz _).trans (hz _).symm

omit [ConnectedSpace X] in
theorem both_adjoints (D : LineCocycle E X κ) (hsq : 0 < L.intersectionNumber h L) :
    ∃ n : ℤ, 0 < (L.power n).intersectionNumber h (L.power n) ∧
      0 < ((L.power n).homLine D).intersectionNumber h ((L.power n).homLine D) ∧
      0 < (((L.power n).power (-1)).homLine D).intersectionNumber h
        (((L.power n).power (-1)).homLine D) := by
  let a := L.intersectionNumber h L
  let b := L.intersectionNumber h D
  let c := D.intersectionNumber h D
  let n := |c| + 2 * |b| + 1
  have hx : 1 ≤ a := hsq
  have hn : 1 ≤ n := by have hb := abs_nonneg b;have hc := abs_nonneg c; unfold n; omega
  have he : 0 < n * (n * a) := by
    have h1 : 0 < n := hn
    exact mul_pos h1 (mul_pos h1 hsq)
  have hbound : 2 * n * |b| + |c| < n * (n * a) := by
    have hlow := mul_le_mul_of_nonneg_left hx (show 0 ≤ n*n from mul_self_nonneg _)
    have hc := mul_le_mul_of_nonneg_right hn (abs_nonneg c)
    have hid : n*n = n*|c| + 2*n*|b| + n := by
      conv => lhs;rhs;unfold n
      ring
    rw [mul_one, mul_assoc] at hlow
    omega
  have hb := mul_le_mul_of_nonneg_left (le_abs_self b) (show 0 ≤ 2*n by omega)
  have hb' := mul_le_mul_of_nonneg_left (neg_le_abs b) (show 0 ≤ 2*n by omega)
  refine ⟨n,?_,?_,?_⟩
  · rw [intersectionNumber_power_left,intersectionNumber_power_right]
    exact he
  all_goals
    simp only [intersectionNumber_homLine_left, intersectionNumber_homLine_right,
      intersectionNumber_power_left,intersectionNumber_power_right,intersectionNumber_comm h D L]
    unfold a b c at *
    nlinarith [neg_le_abs (D.intersectionNumber h D)]

include ha in
theorem empty_high_power (hsq : 0 < L.intersectionNumber h L) :
    ∃ n : ℤ, 0 < (L.power n).intersectionNumber h (L.power n) ∧ NoPairSections (L.power n) := by
  obtain ⟨n,h1,h2,h3⟩ := both_adjoints h L (canonicalLine E X) hsq
  refine ⟨n,h1,empty_positive_square h _ ha h1,empty_positive_square h _ ha ?_,
    empty_positive_square h _ ha h2,empty_positive_square h _ ha h3⟩
  simpa only [intersectionNumber_power_left (m:=-1),
    intersectionNumber_power_right (m:=-1),neg_one_mul,neg_neg] using h1

end ComplexGeometry.SurfaceAnalysis
