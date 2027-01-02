module

import ComplexGeometry.Surface.AlgebraicDimension.CanonicalMovingGrowth
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.FixedFactor

/-!
# Common pluricanonical denominators on a surface of general type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hk : kodairaDimension E M = 2)

include d hk

/-- For a prescribed finite family the same denominator works for all
members, and its degree can be any sufficiently large integer. -/
theorem eventually_canonical_denominator_of_kodairaDimension_two
    {I : Type*} [Fintype I] (f : I → meromorphicFunctions E M) :
    ∀ᶠ n : ℕ in atTop, ∃ (t : canonicalPower E M (n : ℤ)) (ht : Dense {x | t.val x ≠ 0})
      (s : I → canonicalPower E M (n : ℤ)), ∀ i, meromorphicQuotient
        (L := (canonicalLine E M).power n) (s i) t ht = f i := by
  obtain ⟨A, q, hq, p, hp⟩ := exists_common_denominator f
  have hne : q ≠ 0 := by
    obtain ⟨x, hx⟩ := hq.nonempty
    intro h
    exact hx (by rw [h]; rfl)
  filter_upwards [eventually_nonzero_canonical_twist_of_kodairaDimension_two d hk
    (A.power (-1))] with n hn
  obtain ⟨a, ha⟩ := hn
  change A.Hom ((canonicalLine E M).power n) at a
  have ht := dense_nonzero ((map_ne_zero_iff a.mapSections
    (Hom.mapSections_injective ha)).mpr hne)
  refine ⟨a.mapSections q, ht, fun i ↦ a.mapSections (p i), fun i ↦ ?_⟩
  exact (meromorphicQuotient_mapSections (p i) a hq ht).trans (hp i)

end ComplexGeometry
