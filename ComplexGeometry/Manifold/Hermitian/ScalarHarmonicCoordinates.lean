module

public import ComplexGeometry.Manifold.Hermitian.Dolbeault
import ComplexGeometry.Manifold.Hermitian.Hodge
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormHarmonic

/-!
# Scalar harmonic representatives in arbitrary coordinates

For a compact Hausdorff complex manifold, the comparison of harmonic spaces is
characterized by their common Dolbeault class. The base and trivial-line metrics
may differ. No equality of the corresponding differential forms is asserted.
The model and manifold lie in `Type` as required by typed harmonic forms. The
model of `ScalarLineMetric` itself may lie in any universe.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace ComplexGeometry.HermitianMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (g : HermitianMetric E M) {n : ℕ}
  (e : E ≃L[ℂ] (Fin n → ℂ)) (G : Fundamental.Metric (pure E M e))
  (h : (HolBundle.Line.trivial (coordinateAtlas E M e)).data.Metric)

/-- The typed harmonic representative and the representative in any coordinates
and for any two Hermitian metrics correspond through their Dolbeault class. -/
def scalarHarmonicCoordinatesEquiv (p q : ℕ) : g.harmonicForms p q ≃ₗ[ℂ]
    Hodge.harmonic G h p q :=
  (g.harmonicDolbeaultEquiv p q).trans
    (formHarmonicEquiv E M e G h (scalarFormCoefficients E M e p) q).symm

/-- The coordinate comparison preserves the common Dolbeault class. -/
theorem scalarHarmonicCoordinatesEquiv_apply (p q : ℕ) (v : g.harmonicForms p q) :
    scalarDolbeaultEquiv E M e p q
      (Hodge.harmonicToClass G h p q (g.scalarHarmonicCoordinatesEquiv e G h p q v)) =
      typedDolbeaultClass E M p q ⟨v.val, g.typedDelBar_of_harmonic v.property⟩ := by
  change formHarmonicEquiv E M e G h (scalarFormCoefficients E M e p) q
      (g.scalarHarmonicCoordinatesEquiv e G h p q v) = _
  unfold scalarHarmonicCoordinatesEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, harmonicDolbeaultEquiv_apply]

/-- The coordinate comparison is the unique linear map with this property. -/
theorem scalarHarmonicCoordinatesEquiv_unique (p q : ℕ)
    (f : g.harmonicForms p q →ₗ[ℂ] Hodge.harmonic G h p q)
    (hf : ∀ v, scalarDolbeaultEquiv E M e p q (Hodge.harmonicToClass G h p q (f v)) =
      typedDolbeaultClass E M p q ⟨v.val, g.typedDelBar_of_harmonic v.property⟩) :
    f = (g.scalarHarmonicCoordinatesEquiv e G h p q).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply (formHarmonicEquiv E M e G h (scalarFormCoefficients E M e p) q).injective
  change scalarDolbeaultEquiv E M e p q (Hodge.harmonicToClass G h p q (f v)) =
    scalarDolbeaultEquiv E M e p q
      (Hodge.harmonicToClass G h p q (g.scalarHarmonicCoordinatesEquiv e G h p q v))
  exact (hf v).trans (g.scalarHarmonicCoordinatesEquiv_apply e G h p q v).symm

end ComplexGeometry.HermitianMetric
