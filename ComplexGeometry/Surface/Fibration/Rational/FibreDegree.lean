module

public import ComplexGeometry.Surface.Fibration.Divisor.ProperFibreGenus
public import ComplexGeometry.Surface.Fibration.Intersection.FibreNumericalClass
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
public import ComplexGeometry.Surface.Elliptic.Period.FibreMultiplicity

/-!
# A connected fibration of negative canonical fibre degree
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
/-- A single connected smooth fibre suffices for the lower bound on the
arithmetic genus. The input fibre may be singular. -/
theorem canonical_degree_of_negative_fibre
    (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0) :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
      arithmeticGenus (fibreDivisorSection hp b) = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have := hs.connectedSpace hp.continuous
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨c,hr⟩ :=
    (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).nonempty
  have hg := arithmeticGenus_fibre_of_one_regularFibre hp b hp.continuous.isProperMap e c hr (hc c)
  let D := IsCompactDivisor.of_surjective_fibre hp b hs
  have hf := D.fibre_arithmeticGenus hp b d
  rw [D.degree_eq_intersectionNumber] at hf
  omega

omit [ConnectedSpace M] in
theorem fibreMultiplicity_one_of_arithmeticGenus_zero [PreconnectedSpace M]
    (d : finrank ℂ E = 2) (hz : arithmeticGenus (fibreDivisorSection hp b) = 0) :
    fibreMultiplicity hp hs b = 1 := by
  let D := IsCompactDivisor.of_surjective_fibre hp b hs
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := hs b
  have he := D.primitive_arithmeticGenus d ⟨x,(fibreDivisorSection_zero_iff hp b x).mpr hx⟩
    (D.fibre_self_intersection hp b d)
  rw [hz,zero_sub] at he
  rw [fibreMultiplicity_eq hp hs b D]
  have hd : (D.multiplicity : ℤ) ∣ 1 := by
    rw [← dvd_neg]
    exact ⟨_,he⟩
  exact Nat.dvd_one.mp (by exact_mod_cast hd)

end ComplexGeometry
