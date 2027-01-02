module

import ComplexGeometry.Surface.Fibration.Irregular.ShiftComponent
import ComplexGeometry.Surface.Intersection.EffectiveShift
public import Mathlib.Data.Nat.Find
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Fibration.Irregular.EllipticComponent

/-!
# Maximality prevents an effective divisor in the canonical direction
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
  (hll : L.intersectionNumber d L = 0)

include ha h hk hp hs hz hq hg hf hfl hkl ho ht hll

/-- A hypothetical effective line orthogonal to the same curves as the
canonical line would contradict the top cohomology comparison. -/
theorem second_excess_of_effective_shift :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  classical
  let F := (line (point b)).pullback hp
  let P : ℕ → Prop := fun j ↦
    ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ j
  obtain ⟨S, D, Y, -, -, hkr, hrr, hg', hsm, a, -, hb, he⟩ :=
    exists_horizontal_elliptic_component hp b hg hfl h hkl ho ht
  have ha' : P a := ⟨S, D, Y, hkr, hrr, hg', hsm, he⟩
  let k := Nat.findGreatest P (F.intersectionNumber d L).toNat
  have hmax : P k :=
    Nat.findGreatest_spec (P := P) (show a ≤ (F.intersectionNumber d L).toNat by
      unfold F
      omega) ha'
  obtain ⟨S', D', Y', hkr', hrr', hg'', hsm', he'⟩ := hmax
  have hnf := isNefOnCurves_fiber hp hs b d
  by_contra hex
  obtain ⟨n, hn, v, hv⟩ := (exists_shift_power_or_excess ha hq hnf
    D'.isReduced_reducedSection Y' hsm' hg'' hz hf hkr' hrr' hfl hkl (ho _ hkr') hll
    he').resolve_right hex
  obtain ⟨j, hj, hu, hP⟩ := (larger_exponent_of_shift_or_excess ha h hk hp hs b
    hz hq hg hf hfl hkl ho ht hn hv).resolve_right hex
  exact hj.not_ge (Nat.le_findGreatest (P := P)
    (show j ≤ (F.intersectionNumber d L).toNat by unfold F; omega) hP)

end ComplexGeometry
