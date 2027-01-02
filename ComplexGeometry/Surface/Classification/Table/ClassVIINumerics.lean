module

public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.Period.Trace.Periods
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
import ComplexGeometry.Sheaf.Duality.Dimensions
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology

/-! # Cohomological numbers of class VII surfaces -/

@[expose] public noncomputable section
open Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module LineCocycle ANNSComparison SerreDuality

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A class VII surface has irregularity one and vanishing holomorphic Euler characteristic. -/
theorem IsClassVII.irregularity_and_euler (h : IsClassVII E X) :
    finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0 := by
  have hqlo := firstBetti_le_twice_irregularity E X
  change firstBettiNumber X ≤ _ at hqlo
  have hqhi := SurfaceAnalysis.Potentials.twice_irregularity_le (M := X) h.1.dimension
  have hqpos : 0 < finrank ℂ (holomorphicCohomology E X 1) := by
    by_contra hq
    have hz : finrank ℂ (holomorphicCohomology E X 1) = 0 := by omega
    rw [h.2.2] at hqlo
    simp [hz] at hqlo
  have hbound : 2 * finrank ℂ (holomorphicCohomology E X 1) ≤ 2 := by
    rw [h.2.2] at hqhi
    norm_num at hqhi
    exact_mod_cast hqhi
  have hq : finrank ℂ (holomorphicCohomology E X 1) = 1 := by omega
  have hp := (kodairaDimension_eq_bot_iff E X).mp h.2.1 1 (by decide)
  unfold plurigenus at hp
  rw [← canonicalLine_sections,Nat.cast_one,(canonicalLine E X).power_one] at hp
  have htwo := dual_structure E X (model E h.1.dimension)
  rw [hp] at htwo
  have hvan (q : ℕ) (hq : 3 ≤ q) : Subsingleton (holomorphicCohomology E X q) :=
    vanishes_structure E X (model E h.1.dimension) (by omega)
  have hχ := structureEulerChar_three_terms hvan
  rw [hq,htwo] at hχ
  exact ⟨hq,htwo,by simpa using hχ⟩
end ComplexGeometry
