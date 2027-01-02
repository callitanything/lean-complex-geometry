module

public import ComplexGeometry.LineBundle.Cohomology.SerreDuality
public import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Tensor.PowerHomDimension
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

@[expose] public section

/-! The irregularity and first plurigenus in the structure Euler characteristic. -/

noncomputable section
namespace ComplexGeometry
open Module LineCocycle IsManifold
open scoped ContDiff Manifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem surface_structure_euler (d : finrank ℂ E = 2) :
    structureEulerChar E X = 1 - (finrank ℂ (holomorphicCohomology E X 1) : ℤ)
      + (plurigenus E X 1 : ℤ) := by
  have hv (q : ℕ) (hq : 3 ≤ q) : Subsingleton (holomorphicCohomology E X q) := by
    let := (trivial E X).subsingleton_cohomology_of_finrank_lt (q := q) (by omega)
    exact (moduleCohomologyEquiv q (trivialModuleIso E X)).symm.injective.subsingleton
  have ht := ((canonicalLine E X).power 0).finrank_top_cohomology
  rw [d, finrank_homLine_power_self, sub_zero, canonicalLine_sections,
    (moduleCohomologyEquiv 2 (canonicalLine E X).powerZeroIso.moduleIso).finrank_eq,
    (moduleCohomologyEquiv 2 (trivialModuleIso E X)).finrank_eq] at ht
  rw [structureEulerChar_three_terms hv, ht]
  rfl

end ComplexGeometry
