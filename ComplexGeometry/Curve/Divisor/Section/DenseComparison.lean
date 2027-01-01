module

public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Divisor.ZeroDivisorComparison

/-!
# Recovering a section from its zero divisor

The canonical section of the effective zero divisor determines the original
line and section up to a unique section-preserving isomorphism. The result
also applies to empty and disconnected curves.
-/

public section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {s : L.sections}

/-- The canonical section of the zero divisor recovers a section with dense
nonzero locus up to a unique line isomorphism. -/
theorem existsUnique_iso_zeroDivisorOfDense (hs : Dense {x | s.val x ≠ 0}) :
    ∃! e : (CurveDivisor.line (L.zeroDivisorOfDense s hs)).Iso L,
      e.sectionsEquiv (CurveDivisor.canonicalSection _ (L.zeroDivisorOfDense_nonneg hs)) = s := by
  let D := L.zeroDivisorOfDense s hs
  let hD : 0 ≤ D := L.zeroDivisorOfDense_nonneg hs
  have hd := CurveDivisor.canonicalSection_dense_ne_zero D hD
  apply (zeroDivisorOfDense_eq_iff_existsUnique_iso hd hs).mp
  exact CurveDivisor.zeroDivisorOfDense_canonicalSection D hD

end ComplexGeometry.LineCocycle
