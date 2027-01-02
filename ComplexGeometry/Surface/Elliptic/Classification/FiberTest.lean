module

public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
import ComplexGeometry.Surface.Elliptic.BlowdownPullback

/-!
# The elliptic test at an arbitrary value of a connected surface fibration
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
  [T2Space B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : ∀ b, IsConnected (p ⁻¹' {b})) (b : B)

include hc

theorem isEllipticFibration_iff_arithmeticGenus_one (d : finrank ℂ E = 2) :
    IsEllipticFibration E p ↔ arithmeticGenus (fiberDivisorSection hp b) = 1 := by
  have hs : Surjective p := fun c ↦ (hc c).nonempty
  have := hs.connectedSpace hp.continuous
  constructor
  · intro f
    obtain ⟨e,c,hd,hc',hg⟩ := f.exists_regularFiber
    rw [arithmeticGenus_fiber_of_one_regularFiber hp b f.proper e c hd hc']
    exact_mod_cast hg
  · intro h
    let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
    refine ⟨hp,hp.continuous.isProperMap,⟨b⟩,hc,d,fun c hd ↦ ?_⟩
    rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e c hd (hc c)] at h
    exact_mod_cast h

variable {d : finrank ℂ E = 2} (h : (canonicalLine E M).IsNefOnCurves d)

include h

theorem arithmeticGenus_fiber_pos_of_nef :
    0 < arithmeticGenus (fiberDivisorSection hp b) := by
  have D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
  have hi := h.intersection_nonneg D.dense
  rw [← D.degree_eq_intersectionNumber, ← D.fiber_arithmeticGenus hp b d] at hi
  omega

end ComplexGeometry
