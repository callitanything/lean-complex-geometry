module

import ComplexGeometry.Surface.Intersection.IsotropicTest
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers

/-!
# Strict positivity of the canonical degree on fibers in the residual case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)

include ha h hk hs

theorem canonical_intersection_fiber_pos_of_nef_of_bot :
    0 < (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) := by
  have := hs.compactSpace hp.continuous
  have := hs.connectedSpace hp.continuous
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have D := IsCompactDivisor.of_dense (dense_fiberDivisorSection hp b ⟨x,hc⟩)
  have he := D.fiber_self_intersection hp b d
  rw [D.degree_eq_intersectionNumber] at he
  obtain ⟨n,hn⟩ := unbounded_sections_fiber hp hs b 1
  exact IsNefOnCurves.canonical_intersection_pos_of_nef_of_bot ha h hk
    (isNefOnCurves_fiber hp hs b d) he hn

/-- The full fiber includes all multiplicities. Connectedness is not
needed for this bound. -/
theorem two_le_arithmeticGenus_fiber_of_nef_of_bot :
    2 ≤ arithmeticGenus (fiberDivisorSection hp b) := by
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have D := IsCompactDivisor.of_dense (dense_fiberDivisorSection hp b ⟨x,hc⟩)
  have hn := canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b
  rw [← D.degree_eq_intersectionNumber, ← D.fiber_arithmeticGenus hp b d] at hn
  omega

theorem two_le_genus_regularFiber_of_nef_of_bot (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFiberAtlas e hp b hd).genus := by
  have := hs.connectedSpace hp.continuous
  have hg := two_le_arithmeticGenus_fiber_of_nef_of_bot ha h hk hp hs b
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd hc] at hg
  omega

end ComplexGeometry
