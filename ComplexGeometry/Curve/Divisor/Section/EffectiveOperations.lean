module

public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Divisor.DivisorClass

/-!
# Canonical sections of sums of effective divisors

The tensor comparison of divisor lines sends the product of the canonical
sections to the canonical section of the sum. Nonnegativity prevents the
coefficients from canceling at a point.
-/

public section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical
namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (D D' : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D) (hD' : 0 ≤ D')

/-- The tensor isomorphism carries the product of the two canonical sections
to the canonical section of the sum. -/
theorem tensorIso_canonicalSections :
    (tensorIso D D').sectionsEquiv ((line D).tensorSections (line D')
      (canonicalSection D hD) (canonicalSection D' hD')) =
      canonicalSection (D + D') (add_nonneg hD hD') := by
  apply Subtype.ext
  funext x
  rw [LineCocycle.Iso.sectionsEquiv_apply, tensorIso_apply, one_mul,
    LineCocycle.tensorSections_apply, canonicalSection_apply, canonicalSection_apply,
    canonicalSection_apply]
  change (if D x = 0 then (1 : ℂ) else 0) * (if D' x = 0 then 1 else 0) =
    (if D x + D' x = 0 then 1 else 0)
  have h₁ : (0 : ℤ) ≤ D x := hD x
  have h₂ : (0 : ℤ) ≤ D' x := hD' x
  have hsum : D x + D' x = 0 ↔ D x = 0 ∧ D' x = 0 := by omega
  by_cases h : D x = 0 <;> by_cases h' : D' x = 0 <;> simp [h,h',hsum]

end ComplexGeometry.CurveDivisor
