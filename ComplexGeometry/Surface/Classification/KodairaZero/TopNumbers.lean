module

public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.LineBundle.Tensor.Iso
import ComplexGeometry.LineBundle.Tensor.PowerHomDimension

/-!
# The top two comparison numbers from the zeroth and first canonical twists
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X]

/-- One line comparison covers the two canonical twists and detects
strict excess in degree two on every point-indexed line. -/
theorem top_comparisons_or_line_discrepancy :
    ((¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) ∧
      finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1 ∧
      finrank ℂ ((canonicalLine E X).cohomology 2) = 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  refine or_iff_not_imp_right.mpr fun he ↦ ?_
  have h (J : LineCocycle E X X) :
      finrank ℂ (J.homLine (canonicalLine E X)).sections = finrank ℂ (J.cohomology 2) :=
    Classical.byContradiction fun hne ↦ he ⟨J,hne⟩
  refine ⟨fun ⟨J,hJ⟩ ↦ hJ.ne (h J),?_,?_⟩
  · have hz := h ((canonicalLine E X).power 0)
    rw [finrank_homLine_power_self, sub_zero, canonicalLine_sections,
      (moduleCohomologyEquiv 2 (canonicalLine E X).powerZeroIso.moduleIso).finrank_eq,
      (moduleCohomologyEquiv 2 (trivialModuleIso E X)).finrank_eq] at hz
    exact hz.symm
  have ho := h ((canonicalLine E X).power 1)
  rw [finrank_homLine_power_self, sub_self, canonicalLine_sections, power_one] at ho
  exact ho.symm.trans (plurigenus_zero E X)

end ComplexGeometry
