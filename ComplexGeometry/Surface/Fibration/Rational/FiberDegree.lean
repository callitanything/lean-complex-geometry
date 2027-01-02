module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
public import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# A connected fibration of negative canonical fiber degree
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
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (d : finrank ℂ E = 2) (b : B)

include hs hc in
/-- A single connected smooth fiber suffices for the lower bound on the
arithmetic genus. The input fiber may be singular. -/
theorem canonical_degree_of_negative_fiber
    (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0) :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
      arithmeticGenus (fiberDivisorSection hp b) = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have := hs.connectedSpace hp.continuous
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨c,hr⟩ :=
    (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).nonempty
  have hg := arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e c hr (hc c)
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  have hf := D.fiber_arithmeticGenus hp b d
  rw [D.degree_eq_intersectionNumber] at hf
  omega

omit [ConnectedSpace M] in
theorem fiberMultiplicity_one_of_arithmeticGenus_zero [PreconnectedSpace M]
    (d : finrank ℂ E = 2) (hz : arithmeticGenus (fiberDivisorSection hp b) = 0) :
    fiberMultiplicity hp hs b = 1 := by
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := hs b
  have he := D.primitive_arithmeticGenus d ⟨x,(fiberDivisorSection_zero_iff hp b x).mpr hx⟩
    (D.fiber_self_intersection hp b d)
  rw [hz,zero_sub] at he
  rw [fiberMultiplicity_eq hp hs b D]
  have hd : (D.multiplicity : ℤ) ∣ 1 := by
    rw [← dvd_neg]
    exact ⟨_,he⟩
  exact Nat.dvd_one.mp (by exact_mod_cast hd)

end ComplexGeometry
