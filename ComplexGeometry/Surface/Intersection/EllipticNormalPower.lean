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
# A torsion normal line would supply a pluricanonical section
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
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)
  (hg : curveGenus Y.Source = 1)
  (hz : canonicalSquare X d = 0) (hk : kodairaDimension E X = ⊥)
  (hfk : 0 < F.intersectionNumber d (canonicalLine E X))
  (hkr : (canonicalLine E X).intersectionNumber d R = 0)
  (hrr : R.intersectionNumber d R = 0)

include ha hq hf hr hs hg hz hk hfk hkr hrr in
theorem normal_power_ne_one_or_excess :
    (∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hex : ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr hex
  left
  intro l hl he
  let K := canonicalLine E X
  have ht : ((K.power l).pullback Y.holomorphic).IsTrivial := by
    rw [pullback_power, ← picardClass_eq_one_iff, picardClass_power, zpow_natCast,
      hr.canonical_restriction_of_genus_one d Y hg hs, inv_pow, he, inv_one]
  have hp : 0 < F.intersectionNumber d (K.power l) := by
    rw [intersectionNumber_power_right]
    exact mul_pos (Int.natCast_pos.mpr hl) hfk
  have hkk : K.intersectionNumber d K = 0 := hz
  obtain ⟨n, hn, hv⟩ := (exists_power_of_trivial_restriction_or_excess ha hq hf hr Y hs ht
    hp hkr (by rw [intersectionNumber_power_right, hkk, mul_zero]) hrr
    (by rw [intersectionNumber_power_left, hkr, mul_zero])
    (by rw [intersectionNumber_power_left, intersectionNumber_power_right, hkk, mul_zero,
      mul_zero])).resolve_right hex
  rw [power_power, ← Nat.cast_mul] at hv
  obtain ⟨v, hv⟩ := hv
  let := (K.power (l * n : ℕ)).finiteDimensional_sections
  have hne : 0 < finrank ℂ (K.power (l * n : ℕ)).sections :=
    finrank_pos_iff.mpr (nontrivial_of_ne v 0 hv)
  exact hne.ne' ((kodairaDimension_eq_bot_iff E X).mp hk _ (Nat.mul_pos hl hn))

end ComplexGeometry.LineCocycle
