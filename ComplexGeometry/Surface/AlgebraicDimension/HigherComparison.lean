module

import ComplexGeometry.Surface.Divisor.Cohomology.HigherTwist
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil

/-!
# Higher cohomology of any line in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable [ConnectedSpace M] (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2)

include d ha

/-- The isomorphism here depends on choices of effective divisors. -/
theorem nonempty_higher_equiv_of_algebraicDimension_two (B : LineCocycle E M ι)
    (q : ℕ) (hq : 3 ≤ q) :
    Nonempty (B.cohomology q ≃ₗ[ℂ] (trivial E M).cohomology q) := by
  obtain ⟨A, u, _, hu, _, _, hp, _⟩ := exists_positive_pencil d ha
  obtain ⟨m, v, hv⟩ := (eventually_nonzero_twist d B hu hp).exists
  obtain ⟨e⟩ := nonempty_cohomology_tensor_equiv d B (dense_powSection hu m) q hq
  let K := B.tensor (A.power m)
  obtain ⟨f⟩ := nonempty_cohomology_tensor_equiv d (trivial E M) (K.dense_nonzero hv) q hq
  exact ⟨e.trans (f.trans (moduleCohomologyEquiv q K.trivialTensor.moduleIso)).symm⟩

theorem subsingleton_higher_iff_of_algebraicDimension_two (B : LineCocycle E M ι)
    (q : ℕ) (hq : 3 ≤ q) :
    Subsingleton (B.cohomology q) ↔ Subsingleton (holomorphicCohomology E M q) := by
  obtain ⟨e⟩ := nonempty_higher_equiv_of_algebraicDimension_two d ha B q hq
  exact (e.trans (moduleCohomologyEquiv q (trivialModuleIso E M))).toEquiv.subsingleton_congr

/-- Terms above degree two cancel in the difference. -/
theorem euler_difference_of_algebraicDimension_two (B : LineCocycle E M ι) :
    B.holomorphicEulerChar - structureEulerChar E M =
      ((finrank ℂ B.sections : ℤ) - finrank ℂ (B.cohomology 1) + finrank ℂ (B.cohomology 2)) -
        (1 - finrank ℂ (holomorphicCohomology E M 1) +
          finrank ℂ (holomorphicCohomology E M 2) : ℤ) := by
  let T := trivial E M
  obtain ⟨n, ⟨hb, ht⟩, hn⟩ := ((B.eventually_holomorphicEulerChar_eq_sum.and
    T.eventually_holomorphicEulerChar_eq_sum).and (eventually_ge_atTop 3)).exists
  change B.holomorphicEulerChar - T.holomorphicEulerChar = _
  rw [hb, ht, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.range_mono hn) (by
    intro q _ hq
    obtain ⟨e⟩ := nonempty_higher_equiv_of_algebraicDimension_two d ha B q
      (le_of_not_gt (mt Finset.mem_range.mpr hq))
    change _ - _ * (finrank ℂ (T.cohomology q) : ℤ) = 0
    rw [e.finrank_eq, sub_self])]
  have ht₀ : finrank ℂ (T.cohomology 0) = 1 :=
    T.cohomologyZero.finrank_eq.trans (isTrivial_trivial E M).finrank_eq_one
  have hT (j : ℕ) : finrank ℂ (T.cohomology j) = finrank ℂ (holomorphicCohomology E M j) :=
    (moduleCohomologyEquiv j (trivialModuleIso E M)).finrank_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, B.cohomologyZero.finrank_eq,
    ht₀, hT 1, hT 2, pow_zero, pow_one, neg_one_sq, Nat.cast_one]
  ring

end ComplexGeometry.LineCocycle
