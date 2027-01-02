module

public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# K3 and properly elliptic surfaces
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- The K3 condition in BHPV, Chapter VI, p. 245, using the order of the
canonical line and the vanishing of the first structure cohomology. -/
def IsK3Surface : Prop :=
  IsCompactComplexSurface E X ∧ canonicalOrder E X = 1 ∧ Subsingleton (holomorphicCohomology E X 1)

/-- A properly elliptic surface as in BHPV, Chapter VI, p. 246.
The fibration need not come with a section. -/
def IsProperlyEllipticSurface : Prop :=
  IsEllipticSurface E X ∧ kodairaDimension E X = 1

theorem isK3Surface_iff :
    IsK3Surface E X ↔ IsCompactComplexSurface E X ∧ (canonicalLine E X).IsTrivial ∧
      finrank ℂ (holomorphicCohomology E X 1) = 0 := by
  rw [IsK3Surface, LineCocycle.isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
  refine and_congr_right fun h ↦ ?_
  have := h.compact
  have := h.hausdorff
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  rw [finrank_zero_iff]

variable {E X}

theorem IsK3Surface.firstBettiNumber_eq_zero (h : IsK3Surface E X) :
    firstBettiNumber X = 0 := by
  have := h.1.compact
  have := h.1.hausdorff
  have := h.1.connected
  have hq := ((isK3Surface_iff E X).mp h).2.2
  have hb := firstBetti_le_twice_irregularity E X
  simpa [hq] using hb

end ComplexGeometry
