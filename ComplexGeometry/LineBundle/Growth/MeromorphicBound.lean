module

import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios
import ComplexGeometry.LineBundle.Growth.Powers
import ComplexGeometry.Algebra.Polynomial.GrowthOnSupport
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Algebra.Polynomial.TranscendenceBound
public import ComplexGeometry.LineBundle.Section.Operations
import ComplexGeometry.Divisor.Jet.QuotientValue

/-!
# Bounding the algebraic dimension by the complex dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]

/-- Independent meromorphic functions give a lower growth bound for powers of a single line. -/
theorem exists_power_lower_of_independent_functions [CompactSpace M] [T2Space M] {k : ℕ}
    {f : Fin k → meromorphicFunctions E M} (h : AlgebraicIndependent ℂ f) :
    ∃ L : LineCocycle E M (Fin k → M), ∀ n D : ℕ, k * n ≤ D →
      (n + 1) ^ k ≤ finrank ℂ (L.power D).sections := by
  obtain ⟨L, t, ht, s, hs⟩ := exists_common_denominator f
  let w : Fin (k + 1) → L.sections := Fin.cons t s
  have hw : Dense {x | (w 0).val x ≠ 0} := by simpa [w] using ht
  have he : (fun i : Fin k ↦ meromorphicQuotient (w i.succ) (w 0) hw) = f := by
    funext i
    simpa [w] using hs i
  exact ⟨L, finrank_power_lower_of_independent_ratios w hw (he.symm ▸ h)⟩

variable (E M) [CompactSpace M] [T2Space M]

/-- On a compact Hausdorff complex manifold, the algebraic dimension is at most the complex
dimension. The proof clears denominators simultaneously. -/
theorem algebraicDimension_le_finrank :
    algebraicDimension E M ≤ (finrank ℂ E : Cardinal) := by
  apply trdeg_le_nat_of_not_algebraicIndependent
  intro f hf
  obtain ⟨L, hl⟩ := exists_power_lower_of_independent_functions hf
  obtain ⟨C, _, hC⟩ := L.exists_finrank_power_bound
  exact (Nat.not_succ_le_self _) (exponent_le_of_growth
    (p := finrank ℂ E + 1) (q := finrank ℂ E) (d := finrank ℂ E + 1) (C := C)
    fun n ↦ (hl n _ le_rfl).trans (hC _))

end ComplexGeometry
