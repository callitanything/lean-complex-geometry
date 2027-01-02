module

import ComplexGeometry.Surface.Fibration.Irregular.EllipticComponent
import ComplexGeometry.Surface.Intersection.EllipticNormalPower
import ComplexGeometry.Surface.Intersection.LargerExponent
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers

/-!
# A new horizontal component increases the bounded exponent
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
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : C)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hg : 1 ≤ curveGenus C)
  {ι : Type} {L : LineCocycle E X ι} {t : L.sections}
  (hf : 0 < ((line (point b)).pullback hp).intersectionNumber d (canonicalLine E X))
  (hfl : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
  (hkl : (canonicalLine E X).intersectionNumber d L = 0)
  (ho : ∀ R : LineCocycle E X X, (canonicalLine E X).intersectionNumber d R = 0 →
    L.intersectionNumber d R = 0) (ht : t ≠ 0)

include ha h hk hp hs hz hq hg hf hfl hkl ho ht

theorem larger_exponent_of_shift_or_excess {k n : ℕ} (hn : 0 < n)
    {v : ((L.tensor ((canonicalLine E X).power k)).power n).sections} (hv : v ≠ 0) :
    (∃ j : ℕ, k < j ∧ (j : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
      ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ j) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  let K := canonicalLine E X
  let F := (line (point b)).pullback hp
  let A := (L.tensor (K.power k)).power n
  have hfa : 0 < F.intersectionNumber d A := by
    unfold A
    rw [intersectionNumber_power_right, intersectionNumber_tensor_right,
      intersectionNumber_power_right]
    exact mul_pos (Int.natCast_pos.mpr hn)
      (add_pos_of_pos_of_nonneg hfl (mul_nonneg (Int.natCast_nonneg _) hf.le))
  have hka : K.intersectionNumber d A = 0 := by
    unfold A
    rw [intersectionNumber_power_right, intersectionNumber_tensor_right,
      intersectionNumber_power_right, show K.intersectionNumber d K = 0 from hz,
      hkl, mul_zero, add_zero, mul_zero]
  have hoa : ∀ R : LineCocycle E X X, K.intersectionNumber d R = 0 →
      A.intersectionNumber d R = 0 := by
    intro R hu
    unfold A
    rw [intersectionNumber_power_left, intersectionNumber_tensor_left,
      intersectionNumber_power_left, ho R hu, hu, mul_zero, add_zero, mul_zero]
  obtain ⟨S, D, Y, -, hfr, hkr, hrr, hg', hsm, a, ha', -, he⟩ :=
    exists_horizontal_elliptic_component hp b hg hfa h hka hoa hv
  have hr := D.isReduced_reducedSection
  have hnf := isNefOnCurves_fiber hp hs b d
  rcases normal_power_ne_one_or_excess ha hq hnf hr Y hsm hg' hz hk hf hkr hrr with hi | hex
  · obtain ⟨j, hj, hb, he'⟩ := hr.exists_larger_exponent Y hg' hsm hnf hfr hrr
      (ho _ hkr) ht hi ha' he
    exact Or.inl ⟨j, hj, hb, S, D, Y, hkr, hrr, hg', hsm, he'⟩
  exact Or.inr hex

end ComplexGeometry
