module

import ComplexGeometry.Surface.Intersection.PositiveTest
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass

/-!
# Lower bounds on the arithmetic genus of a fiber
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
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)

include hs

omit [CompactSpace B] [ConnectedSpace B] in
omit [T2Space B] in
theorem arithmeticGenus_fiber_pos_of_kodairaDimension_ne_bot (d : finrank ℂ E = 2)
    (hn : kodairaDimension E M ≠ ⊥) : 0 < arithmeticGenus (fiberDivisorSection hp b) := by
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have D := IsCompactDivisor.of_dense (dense_fiberDivisorSection hp b ⟨x,hc⟩)
  obtain ⟨m,hm,s,hs'⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hn
  change ((canonicalLine E M).power m).sections at s
  have hi := (isNefOnCurves_fiber hp hs b d).intersection_nonneg
    (((canonicalLine E M).power m).dense_nonzero hs')
  rw [intersectionNumber_comm, intersectionNumber_power_left,
    ← D.degree_eq_intersectionNumber, ← D.fiber_arithmeticGenus hp b d] at hi
  have := nonneg_of_mul_nonneg_right hi (Int.natCast_pos.mpr hm)
  omega

/-- This estimate includes the full Cartier divisor over each critical value. -/
theorem IsSurfaceOfGeneralType.two_le_arithmeticGenus_fiber (h : IsSurfaceOfGeneralType E M) :
    2 ≤ arithmeticGenus (fiberDivisorSection hp b) := by
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have D := IsCompactDivisor.of_dense (dense_fiberDivisorSection hp b ⟨x,hc⟩)
  have hi := (isNefOnCurves_fiber hp hs b h.1.dimension).canonical_intersection_pos
    h.1.dimension (unbounded_sections_fiber hp hs b) h
  rw [← D.degree_eq_intersectionNumber, ← D.fiber_arithmeticGenus hp b h.1.dimension] at hi
  omega

theorem IsSurfaceOfGeneralType.two_le_genus_regularFiber (h : IsSurfaceOfGeneralType E M)
    (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFiberAtlas e hp b hd).genus := by
  have hg := h.two_le_arithmeticGenus_fiber hp hs b
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd hc] at hg
  omega

end ComplexGeometry
