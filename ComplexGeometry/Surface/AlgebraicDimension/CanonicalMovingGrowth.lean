module

import ComplexGeometry.Surface.AlgebraicDimension.MovingGrowth
import ComplexGeometry.Surface.AlgebraicDimension.MovingDenominator
import ComplexGeometry.Manifold.Canonical.Growth.GrowthCriterion
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.Manifold.Canonical.Growth.Comparison
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# Plurigenera of surfaces of general type in every sufficiently large degree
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

include hk

/-- A positive divisor is contained in a pluricanonical divisor, even on
a nonminimal surface where the canonical square can be negative. -/
theorem exists_positive_subdivisor_of_kodairaDimension_two :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (w : A.sections),
      Dense {x | w.val x ≠ 0} ∧ 0 < A.intersectionNumber d A ∧
      ∃ m : ℕ, 0 < m ∧ ∃ u : ((canonicalLine E M).power m).sections,
        Dense {x | u.val x ≠ 0} ∧ DividesSection w u := by
  obtain ⟨m, hm, s, hs, hi⟩ := (nat_le_kodairaDimension_iff_independent_ratios E M 2).mp
    (by simpa using hk.ge)
  change Fin 3 → ((canonicalLine E M).power m).sections at s
  obtain ⟨A, w, hw, hd, _, hp⟩ := exists_positive_moving_divisor d
    (L := (canonicalLine E M).power m) (s := s 0) hs (fun i : Fin 2 ↦ s i.succ) hi
  refine ⟨A, w, hw, hp, m * 2, by positivity, ?_⟩
  rw [Nat.cast_mul, ← power_power]
  exact ⟨_, dense_powSection hs 2, hd⟩

include d

theorem eventually_nonzero_canonical_twist_of_kodairaDimension_two
    {ι : Type*} (B : LineCocycle E M ι) :
    ∀ᶠ n : ℕ in atTop, ∃ v : (B.tensor ((canonicalLine E M).power n)).sections, v ≠ 0 := by
  obtain ⟨_, _, hw, hp, _, hm, _, hu, hd⟩ :=
    exists_positive_subdivisor_of_kodairaDimension_two d hk
  exact eventually_nonzero_twist_of_divides_power d B hm hw hp hu hd

theorem eventually_plurigenus_pos_of_kodairaDimension_two :
    ∀ᶠ n : ℕ in atTop, 0 < plurigenus E M n := by
  filter_upwards [eventually_nonzero_canonical_twist_of_kodairaDimension_two d hk
    (trivial E M)] with n hn
  obtain ⟨v, hv⟩ := hn
  let e := ((canonicalLine E M).power n).trivialTensor
  have h := (map_ne_zero_iff e.sectionsEquiv e.sectionsEquiv.injective).mpr hv
  exact (plurigenus_pos_iff E M n).mpr
    ⟨_, (e.sectionsEquiv v).property, fun he ↦ h (Subtype.ext he)⟩

/-- The lower estimate here is for all large degrees, with no congruence
condition and no assumption on the minimality of the surface. -/
theorem eventually_quadratic_of_kodairaDimension_two :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      (m + 1) ^ 2 ≤ B * plurigenus E M m ∧ plurigenus E M m ≤ C * (m + 1) ^ 2 := by
  obtain ⟨B, C, hB, hC, h⟩ := plurigenera_two_sided E M (k := 2) (by simpa using hk)
  refine ⟨B, C, hB, hC, ?_⟩
  filter_upwards [eventually_plurigenus_pos_of_kodairaDimension_two d hk] with n hn
  exact ⟨(h n).2 hn, (h n).1⟩

end ComplexGeometry
