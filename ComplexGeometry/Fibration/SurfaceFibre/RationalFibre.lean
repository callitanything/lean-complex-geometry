module

public import ComplexGeometry.Fibration.Adjunction.FibreAdjunction
public import ComplexGeometry.LineBundle.Log.Period.RationalPullback

/-!
# A regular ruling forces a nonzero rational canonical class

A single immersion of the projective line into the submersion locus
of one level of a map to a curve suffices. The image need not be the
whole level and the map need not be a submersion elsewhere.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [ParacompactSpace M]
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    {i : RiemannSphere → M} {p : M → B} {b : B}
    (hd : finrank ℂ E = 2)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hc : ∀ z, p (i z) = b)
    (hinj : ∀ z, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i z))
    (hsur : ∀ z, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i z)))

include hd hi hp hc hinj hsur

theorem rationalFirstChern_ne_zero_of_rational_fibre :
    (canonicalLine E M).rationalFirstChern ≠ 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,hd])
  intro h
  apply canonical_rationalFirstChern_ne_zero
  exact (fibreAdjunction e hi hp hc hinj hsur).rationalFirstChern_eq.symm.trans
    ((canonicalLine E M).rationalFirstChern_pullback_eq_zero hi h)

theorem secondBettiNumber_pos_of_rational_fibre : 0 < bettiNumber M 2 :=
  pos_of_ne_zero fun h ↦ rationalFirstChern_ne_zero_of_rational_fibre hd hi hp hc hinj hsur
    ((canonicalLine E M).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h)

end ComplexGeometry
