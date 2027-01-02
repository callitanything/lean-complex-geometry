module

import ComplexGeometry.Surface.Intersection.LiftFromCurve
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Effectivity of a power from restriction to a curve of square zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)

include ha hq hf hr hs in
theorem exists_power_of_trivial_restriction_or_excess
    (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hfJ : 0 < F.intersectionNumber d J)
    (hkr : (canonicalLine E X).intersectionNumber d R = 0)
    (hkj : (canonicalLine E X).intersectionNumber d J = 0)
    (hrr : R.intersectionNumber d R = 0)
    (hjr : J.intersectionNumber d R = 0) (hjj : J.intersectionNumber d J = 0) :
    (∃ n : ℕ, 0 < n ∧ ∃ v : (J.power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  let n := (F.intersectionNumber d R + F.intersectionNumber d (canonicalLine E X)).toNat + 1
  have hn : 0 < n := Nat.succ_pos _
  have hpos : F.intersectionNumber d (canonicalLine E X) <
      F.intersectionNumber d (R.homLine (J.power n)) := by
    rw [intersectionNumber_homLine_right, intersectionNumber_power_right]
    have hb : (n : ℤ) ≤ (n : ℤ) * F.intersectionNumber d J :=
      le_mul_of_one_le_right (by positivity) (by omega)
    unfold n at *
    omega
  have hzero : (canonicalLine E X).intersectionNumber d (R.homLine (J.power n)) ≤
      (R.homLine (J.power n)).intersectionNumber d (R.homLine (J.power n)) := by
    have hrj := (intersectionNumber_comm d R J).trans hjr
    simp only [intersectionNumber_homLine_left, intersectionNumber_homLine_right,
      intersectionNumber_power_left, intersectionNumber_power_right, hkr, hkj, hrr, hjr, hrj,
      hjj, mul_zero, sub_zero, le_refl]
  have ht' : ((J.power n).pullback Y.holomorphic).IsTrivial := by
    rw [pullback_power, ← picardClass_eq_one_iff, picardClass_power,
      (picardClass_eq_one_iff _).mpr ht, one_zpow]
  exact (exists_section_of_trivial_restriction_or_excess ha hq hf hr Y hs ht' hpos hzero).imp_left
    fun h ↦ ⟨n, hn, h⟩

end ComplexGeometry.LineCocycle
