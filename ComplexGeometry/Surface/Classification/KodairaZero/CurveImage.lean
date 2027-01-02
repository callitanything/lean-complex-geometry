module

import ComplexGeometry.Surface.Fibration.Irregular.EllipticComponent
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusSubmersion
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Map.Genus
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Curve images of a minimal surface of Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C]
  {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hm hk hp hc

/-- Positive canonical fiber degree would give a horizontal elliptic curve.
At degree zero the fibration itself is elliptic. -/
theorem IsMinimalSurface.curveGenus_le_one_of_kodairaDimension_zero :
    curveGenus C ≤ 1 := by
  by_contra! hg
  have hn : kodairaDimension E X ≠ ⊥ := by simp [hk]
  let d := hm.dimension
  let K := canonicalLine E X
  have h := hm.canonical_isNefOnCurves hn
  have hz : K.intersectionNumber d K = 0 :=
    hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two hn (by simp [hk])
  obtain ⟨m, hm', u, hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hn
  have hf (b : C) : K.intersectionNumber d ((line (point b)).pullback hp) = 0 := by
    let D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
    have hi := h.intersection_nonneg D.dense
    by_contra he
    have hp' : 0 < ((line (point b)).pullback hp).intersectionNumber d (K.power m) := by
      rw [intersectionNumber_power_right, intersectionNumber_comm]
      exact mul_pos (Int.natCast_pos.mpr hm') (lt_of_le_of_ne hi (Ne.symm he))
    obtain ⟨S, R, Y, hy, _, _, _, hy', _⟩ :=
      exists_horizontal_elliptic_component hp b hg.le hp' h
        (by rw [intersectionNumber_power_right, hz, mul_zero])
        (fun A hA ↦ by rw [intersectionNumber_power_left, hA, mul_zero]) hu
    have hle := curveGenus_le_of_surjective (hp.comp Y.holomorphic) hy
    omega
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have f : IsEllipticFibration E p := by
    refine ⟨hp, hp.continuous.isProperMap, inferInstance, hc, d, fun b hd ↦ ?_⟩
    let D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
    have ha := D.fiber_arithmeticGenus hp b d
    rw [D.degree_eq_intersectionNumber, hf,
      arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd (hc b)] at ha
    change (regularFiberAtlas e hp b hd).genus = 1
    omega
  exact hg.ne (f.genus_one_and_submersion_of_ne_one (hm.isRelativelyMinimal p)
    (by omega) (by simp [hk])).1.symm

end ComplexGeometry
