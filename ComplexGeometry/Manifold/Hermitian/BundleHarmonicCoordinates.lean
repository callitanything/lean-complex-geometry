module

public import ComplexGeometry.Manifold.Hermitian.BundleHarmonic
public import ComplexGeometry.Sheaf.Dolbeault.BundleCoordinates

/-!
# Coordinate comparison for harmonic bundle-valued forms

On a compact Hausdorff manifold, any coordinates, local frames, and Hermitian
metrics give a unique harmonic representative of the same sheaf cohomology
class. Changing the metrics may change the form itself. The model and manifold
lie in `Type` for the sheaf of holomorphic forms and `HermitianMetric`.
-/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry.HermitianMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r s n : ℕ}
  (g : HermitianMetric E M) (hf : HasLocalFrames N r) (h : BundleMetric E M N hf)
  (hf' : HasLocalFrames N s) (e : E ≃L[ℂ] (Fin n → ℂ))
  (G : Fundamental.Metric (pure E M e)) (h' : (framedBundle E M e N hf').data.Metric)
  [T2Space M] [CompactSpace M]

/-- Compare harmonic representatives through their common sheaf cohomology class. -/
@[expose] def bundleHarmonicCoordinatesEquiv (p q : ℕ) :
    g.bundleHarmonicForms hf h p q ≃ₗ[ℂ] Hodge.harmonic G h' p q :=
  (g.bundleHarmonicEquiv hf h p q).trans
    (formHarmonicEquiv E M e G h' (bundleFormCoefficients E M e p N hf') q).symm

/-- The compared representatives determine the same sheaf cohomology class. -/
theorem bundleHarmonicCoordinatesEquiv_apply (p q : ℕ)
    (v : g.bundleHarmonicForms hf h p q) :
    bundleDolbeaultEquiv E M e p N hf' q
        (Hodge.harmonicToClass G h' p q (g.bundleHarmonicCoordinatesEquiv hf h hf' e G h' p q v)) =
      g.bundleHarmonicEquiv hf h p q v := by
  exact (formHarmonicEquiv E M e G h' (bundleFormCoefficients E M e p N hf') q).apply_symm_apply _

/-- The class-preserving comparison of harmonic representatives is unique. -/
theorem bundleHarmonicCoordinatesEquiv_unique (p q : ℕ)
    (f : g.bundleHarmonicForms hf h p q →ₗ[ℂ] Hodge.harmonic G h' p q)
    (H : ∀ v, bundleDolbeaultEquiv E M e p N hf' q (Hodge.harmonicToClass G h' p q (f v)) =
      g.bundleHarmonicEquiv hf h p q v) :
    f = (g.bundleHarmonicCoordinatesEquiv hf h hf' e G h' p q).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply (formHarmonicEquiv E M e G h' (bundleFormCoefficients E M e p N hf') q).injective
  exact (H v).trans (g.bundleHarmonicCoordinatesEquiv_apply hf h hf' e G h' p q v).symm

end ComplexGeometry.HermitianMetric
