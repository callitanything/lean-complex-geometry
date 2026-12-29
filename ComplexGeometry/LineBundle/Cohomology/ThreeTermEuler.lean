module

public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.LineBundle.Section.Compact

/-!
# The three terms of the Euler characteristic under higher vanishing
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

namespace LineCocycle

theorem holomorphicEulerChar_three_terms (L : LineCocycle E X ι)
    (h : ∀ q, 3 ≤ q → Subsingleton (L.cohomology q)) :
    L.holomorphicEulerChar = (finrank ℂ L.sections : ℤ) - finrank ℂ (L.cohomology 1) +
      finrank ℂ (L.cohomology 2) := by
  rw [holomorphicEulerChar,moduleEulerChar_eq_sum (A := L.moduleSheaf) (n := 3) h,
    ← L.cohomologyZero.finrank_eq]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

end LineCocycle

open LineCocycle

theorem structureEulerChar_three_terms [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [ConnectedSpace X]
    (h : ∀ q, 3 ≤ q → Subsingleton (holomorphicCohomology E X q)) :
    structureEulerChar E X = 1 - (finrank ℂ (holomorphicCohomology E X 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E X 2) := by
  have hh (q : ℕ) (hq : 3 ≤ q) : Subsingleton ((trivial E X).cohomology q) := by
    let := h q hq
    exact (moduleCohomologyEquiv q (trivialModuleIso E X)).injective.subsingleton
  have ht := isTrivial_trivial E X
  rw [structureEulerChar,holomorphicEulerChar_three_terms _ hh,ht.finrank_eq_one,
    (moduleCohomologyEquiv 1 (trivialModuleIso E X)).finrank_eq,
    (moduleCohomologyEquiv 2 (trivialModuleIso E X)).finrank_eq,Nat.cast_one]

end ComplexGeometry
