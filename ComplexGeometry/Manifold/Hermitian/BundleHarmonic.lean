module

public import ComplexGeometry.Manifold.Hermitian.Bundle
public import ComplexGeometry.Sheaf.Dolbeault.BundleComparison
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormHarmonic

/-!
# Harmonic representatives with bundle coefficients

On a compact Hausdorff complex manifold, Hermitian metrics on the manifold and
on the bundle of a locally framed module determine the unique harmonic
representative of each bundle-valued Dolbeault class. The model and manifold
lie in `Type` as required by `HermitianMetric` and the sheaf of holomorphic forms.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry.HermitianMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r : ℕ}
  (g : HermitianMetric E M) (hf : HasLocalFrames N r) (h : BundleMetric E M N hf)
  [T2Space M] [CompactSpace M]

/-- A harmonic form is closed and so defines a bundle-valued Dolbeault cycle. -/
@[expose] def bundleHarmonicCycle (p q : ℕ) : g.bundleHarmonicForms hf h p q →ₗ[ℂ]
    bundleDolbeaultCycles E M N hf p q :=
  (g.bundleHarmonicForms hf h p q).subtype.codRestrict _ (Hodge.harmonic_closed g.toFundamental h p q)

/-- The closed representative has the same underlying form. -/
theorem bundleHarmonicCycle_apply (p q : ℕ) (v : g.bundleHarmonicForms hf h p q) :
    (g.bundleHarmonicCycle hf h p q v).val = v.val := rfl

/-- The unique harmonic representative equivalence with sheaf cohomology. -/
@[expose] def bundleHarmonicEquiv (p q : ℕ) : g.bundleHarmonicForms hf h p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.coefficientSheaf p N) q :=
  formHarmonicEquiv E M (modelCoordinates E) g.toFundamental h
    (bundleFormCoefficients E M (modelCoordinates E) p N hf) q

/-- Harmonic forms are equivalent to the Dolbeault quotient. -/
@[expose] def bundleHarmonicDolbeaultEquiv (p q : ℕ) : g.bundleHarmonicForms hf h p q ≃ₗ[ℂ]
    bundleDolbeaultCohomology E M N hf p q :=
  (g.bundleHarmonicEquiv hf h p q).trans (bundleDolbeaultSheafEquiv E M N hf p q).symm

/-- The equivalence takes the Dolbeault class of the harmonic form. -/
theorem bundleHarmonicEquiv_apply (p q : ℕ) (v : g.bundleHarmonicForms hf h p q) :
    g.bundleHarmonicEquiv hf h p q v = bundleDolbeaultSheafEquiv E M N hf p q
      (bundleDolbeaultClass E M N hf p q (g.bundleHarmonicCycle hf h p q v)) := rfl

/-- The class of the harmonic representative is its Dolbeault class. -/
theorem bundleHarmonicDolbeaultEquiv_apply (p q : ℕ)
    (v : g.bundleHarmonicForms hf h p q) :
    g.bundleHarmonicDolbeaultEquiv hf h p q v =
      bundleDolbeaultClass E M N hf p q (g.bundleHarmonicCycle hf h p q v) := by
  apply (bundleDolbeaultSheafEquiv E M N hf p q).injective
  rw [show bundleDolbeaultSheafEquiv E M N hf p q
    (g.bundleHarmonicDolbeaultEquiv hf h p q v) = g.bundleHarmonicEquiv hf h p q v from
      (bundleDolbeaultSheafEquiv E M N hf p q).apply_symm_apply _]
  exact g.bundleHarmonicEquiv_apply hf h p q v

/-- Every sheaf cohomology class has a unique harmonic representative. -/
theorem existsUnique_bundleHarmonicRepresentative (p q : ℕ)
    (u : moduleCohomology (HolomorphicForm.coefficientSheaf p N) q) :
    ∃! v : g.bundleHarmonicForms hf h p q, g.bundleHarmonicEquiv hf h p q v = u :=
  (g.bundleHarmonicEquiv hf h p q).bijective.existsUnique u

end ComplexGeometry.HermitianMetric
