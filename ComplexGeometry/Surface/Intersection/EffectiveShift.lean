module

import ComplexGeometry.Surface.Intersection.EffectivePower
import ComplexGeometry.Surface.Normalization.EllipticAdjunction
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Canceling a normal power by adding a canonical multiple
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι : Type} {κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)
  (hg : curveGenus Y.Source = 1)
  (hz : canonicalSquare X d = 0)
  (hfk : 0 < F.intersectionNumber d (canonicalLine E X))
  (hkr : (canonicalLine E X).intersectionNumber d R = 0)
  (hrr : R.intersectionNumber d R = 0)

include ha hq hf hr hs hg hz hfk hkr hrr in
theorem exists_shift_power_or_excess
    (hfl : 0 < F.intersectionNumber d L)
    (hkl : (canonicalLine E X).intersectionNumber d L = 0)
    (hlr : L.intersectionNumber d R = 0) (hll : L.intersectionNumber d L = 0)
    {k : ℕ} (he : (L.pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ k) :
    (∃ n : ℕ, 0 < n ∧
      ∃ v : ((L.tensor ((canonicalLine E X).power k)).power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  let K := canonicalLine E X
  let J := L.tensor (K.power k)
  have ht : (J.pullback Y.holomorphic).IsTrivial := by
    rw [show J = L.tensor (K.power k) from rfl, pullback_tensor, pullback_power, ← picardClass_eq_one_iff,
      picardClass_tensor, picardClass_power, zpow_natCast,
      hr.canonical_restriction_of_genus_one d Y hg hs, inv_pow, he, mul_inv_cancel]
  have hp : 0 < F.intersectionNumber d J := by
    rw [show J = L.tensor (K.power k) from rfl, intersectionNumber_tensor_right,
      intersectionNumber_power_right]
    exact add_pos_of_pos_of_nonneg hfl (mul_nonneg (Int.natCast_nonneg _) hfk.le)
  have hkk : K.intersectionNumber d K = 0 := hz
  have hlk := (intersectionNumber_comm d L K).trans hkl
  have hkj : K.intersectionNumber d J = 0 := by
    rw [show J = L.tensor (K.power k) from rfl, intersectionNumber_tensor_right,
      intersectionNumber_power_right, hkk, hkl, mul_zero, add_zero]
  have hlj : L.intersectionNumber d J = 0 := by
    rw [show J = L.tensor (K.power k) from rfl, intersectionNumber_tensor_right,
      intersectionNumber_power_right, hlk, hll, mul_zero, add_zero]
  apply exists_power_of_trivial_restriction_or_excess ha hq hf hr Y hs ht hp hkr hkj hrr
  · rw [show J = L.tensor (K.power k) from rfl, intersectionNumber_tensor_left,
      intersectionNumber_power_left, hkr, hlr, mul_zero, add_zero]
  · exact (intersectionNumber_tensor_left d L (K.power k) J).trans
      (by rw [intersectionNumber_power_left, hkj, hlj, mul_zero, add_zero])

end ComplexGeometry.LineCocycle
