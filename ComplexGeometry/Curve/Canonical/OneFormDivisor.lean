module

import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrameIso
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates
public import ComplexGeometry.Curve.Divisor.WeilComparison
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic
public import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrame
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Canonical divisors and the canonical cocycle

Having a canonical divisor in the sense of meromorphic one-forms is
equivalent to representing the determinant line. This comparison uses
the orders in fixed local frames, including the signed orders at poles.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T1Space B] (D : Function.locallyFinsupp B ℤ)

omit [T1Space B] in
theorem hasMeromorphicDivisor_oneForm_iff (η : OneForm B) :
    (canonicalLine ℂ B).HasMeromorphicDivisor (oneFormCoefficients B η) D ↔
      (∀ x, η.MeromorphicAt x) ∧ (∀ x, η.order x ≠ ⊤) ∧ η.divisor = toWeil D := by
  have hlocal (x : B) :
      CurveMeromorphicAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η)
          ((canonicalLine ℂ B).indexAt x)) x ∧
        curveMeromorphicOrderAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η)
          ((canonicalLine ℂ B).indexAt x)) x = (D x : WithTop ℤ) ↔
      η.MeromorphicAt x ∧ η.order x = (D x : WithTop ℤ) := by
    change CurveMeromorphicAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η) x) x ∧
      curveMeromorphicOrderAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η) x) x = _ ↔ _
    rw [curveMeromorphicAt_oneForm_iff, curveMeromorphicOrderAt_oneForm]
  constructor
  · intro h
    have hh (x : B) := (hlocal x).mp (h x)
    have hm : ∀ x, η.MeromorphicAt x := fun x ↦ (hh x).1
    have hn : ∀ x, η.order x ≠ ⊤ := fun x ↦ (hh x).2 ▸ WithTop.coe_ne_top
    refine ⟨hm, hn, ?_⟩
    apply Finsupp.ext
    intro x
    have he := η.coe_coeff_divisor hm (hn x)
    rw [(hh x).2] at he
    apply WithTop.coe_injective
    simpa only [WeilDivisor.coeff_eq_apply, toWeil_apply] using he
  · rintro ⟨hm, hn, hd⟩ x
    apply (hlocal x).mpr
    refine ⟨hm x, ?_⟩
    rw [← η.coe_coeff_divisor hm (hn x), hd, WeilDivisor.coeff_eq_apply, toWeil_apply]

theorem isCanonicalDivisor_iff_picardClass :
    IsCanonicalDivisor (toWeil D) ↔ (line D).picardClass = (canonicalLine ℂ B).picardClass := by
  constructor
  · intro hcanonical
    obtain ⟨η, hm, hn, hd⟩ := hcanonical.exists_divisor_eq
    apply (hasMeromorphicDivisor_iff_picardClass (L := canonicalLine ℂ B) (D := D)).mp
    exact ⟨oneFormCoefficients B η, (hasMeromorphicDivisor_oneForm_iff D η).mpr ⟨hm, hn, hd⟩⟩
  · intro h
    obtain ⟨f, hf⟩ := (hasMeromorphicDivisor_iff_picardClass (L := canonicalLine ℂ B) (D := D)).mpr h
    let η := (oneFormCoefficients B).symm f
    have ht := (hasMeromorphicDivisor_oneForm_iff D η).mp (by simpa [η] using hf)
    exact ht.2.2 ▸ isCanonicalDivisor_divisor ht.1 ht.2.1

end ComplexGeometry.CurveDivisor
