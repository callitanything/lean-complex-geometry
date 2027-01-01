module

public import ComplexGeometry.Manifold.Hermitian.Hodge
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault
import ComplexGeometry.Manifold.Hermitian.DolbeaultCoordinates

/-!
# Scalar harmonic representatives for arbitrary line metrics

A Hermitian metric on the manifold and a Hermitian metric on the trivial line
supply harmonic representatives of scalar Dolbeault classes. The model of
`ScalarLineMetric` may lie in any universe. The model and manifold of the typed
harmonic forms are in `Type` as required by the typed-form comparison. Changing a
metric can change the representative.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace ComplexGeometry.HermitianMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- Scalar harmonic forms for a metric on the manifold and an arbitrary metric on
the trivial line, viewed as a subspace of typed forms. -/
def scalarLineHarmonicForms (g : HermitianMetric E M) (h : ScalarLineMetric E M) (p q : ℕ) :
    Submodule ℂ (typedForms E M p q) :=
  (Hodge.harmonic g.toFundamental h p q).map (formEquiv (modelCoordinates E) p q).toLinearMap

/-- The constant metric on the trivial line gives the usual scalar harmonic forms. -/
theorem scalarLineHarmonicForms_constant (g : HermitianMetric E M) (p q : ℕ) :
    g.scalarLineHarmonicForms (constantMetric E M) p q = g.harmonicForms p q := by
  unfold scalarLineHarmonicForms harmonicForms
  rfl

private def scalarLineToCoordinates (g : HermitianMetric E M) (h : ScalarLineMetric E M) (p q : ℕ) :
    g.scalarLineHarmonicForms h p q ≃ₗ[ℂ] Hodge.harmonic g.toFundamental h p q :=
  (Submodule.equivMapOfInjective (formEquiv (modelCoordinates E) p q).toLinearMap
    (formEquiv (modelCoordinates E) p q).injective (Hodge.harmonic g.toFundamental h p q)).symm

private theorem scalarLineToCoordinates_value (g : HermitianMetric E M) (h : ScalarLineMetric E M)
    (p q : ℕ) (v : g.scalarLineHarmonicForms h p q) :
    formEquiv (modelCoordinates E) p q (g.scalarLineToCoordinates h p q v).val = v.val := by
  exact congrArg Subtype.val ((g.scalarLineToCoordinates h p q).symm_apply_apply v)

variable [T2Space M] [CompactSpace M] (g : HermitianMetric E M) (h : ScalarLineMetric E M)

/-- Harmonic scalar forms for the two chosen metrics represent Dolbeault classes
on a compact Hausdorff complex manifold. -/
def scalarLineHarmonicEquiv (p q : ℕ) : g.scalarLineHarmonicForms h p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  (g.scalarLineToCoordinates h p q).trans
    (formHarmonicEquiv E M (modelCoordinates E) g.toFundamental h
      (scalarFormCoefficients E M (modelCoordinates E) p) q)

/-- A harmonic representative for an arbitrary metric on the trivial line, as a closed typed form. -/
def scalarLineCycle (p q : ℕ) : g.scalarLineHarmonicForms h p q →ₗ[ℂ]
    typedDolbeaultCycles E M p q :=
  (g.scalarLineHarmonicForms h p q).subtype.codRestrict _ fun v ↦ by
    change typedDelBar E M p q v.val = 0
    let w := g.scalarLineToCoordinates h p q v
    rw [← g.scalarLineToCoordinates_value h p q v]
    apply (formEquiv (modelCoordinates E) p (q + 1)).symm.injective
    rw [formEquiv_symm_typedDelBar, LinearEquiv.symm_apply_apply,
      Hodge.harmonic_closed g.toFundamental h p q w, LinearEquiv.map_zero]

/-- The underlying typed form of the closed representative is the harmonic form. -/
theorem scalarLineCycle_apply (p q : ℕ) (v : g.scalarLineHarmonicForms h p q) :
    (g.scalarLineCycle h p q v).val = v.val := by
  unfold scalarLineCycle
  rfl

/-- The cohomology equivalence sends a harmonic representative to the class of its
closed typed form. -/
theorem scalarLineHarmonicEquiv_apply (p q : ℕ) (v : g.scalarLineHarmonicForms h p q) :
    g.scalarLineHarmonicEquiv h p q v = typedDolbeaultClass E M p q (g.scalarLineCycle h p q v) := by
  let w := g.scalarLineToCoordinates h p q v
  have hc := typedDolbeaultClass_eq_of_coordinates (modelCoordinates E)
    (g.scalarLineCycle h p q v) ⟨w.val, Hodge.harmonic_closed g.toFundamental h p q w⟩
    (g.scalarLineToCoordinates_value h p q v)
  exact hc.symm

/-- The typed harmonic representative and the representative for an arbitrary
trivial-line metric represent the same cohomology class. -/
def scalarMetricComparison (p q : ℕ) : g.harmonicForms p q ≃ₗ[ℂ] g.scalarLineHarmonicForms h p q :=
  (g.harmonicDolbeaultEquiv p q).trans (g.scalarLineHarmonicEquiv h p q).symm

/-- The comparison commutes with the maps to Dolbeault cohomology. -/
theorem scalarMetricComparison_apply (p q : ℕ) (v : g.harmonicForms p q) :
    g.scalarLineHarmonicEquiv h p q (g.scalarMetricComparison h p q v) =
      g.harmonicDolbeaultEquiv p q v := by
  unfold scalarMetricComparison
  exact (g.scalarLineHarmonicEquiv h p q).apply_symm_apply _

/-- The comparison is uniquely characterized by the common cohomology class. -/
theorem scalarMetricComparison_unique (p q : ℕ)
    (f : g.harmonicForms p q →ₗ[ℂ] g.scalarLineHarmonicForms h p q)
    (hf : ∀ v, g.scalarLineHarmonicEquiv h p q (f v) = g.harmonicDolbeaultEquiv p q v) :
    f = (g.scalarMetricComparison h p q).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply (g.scalarLineHarmonicEquiv h p q).injective
  change g.scalarLineHarmonicEquiv h p q (f v) =
    g.scalarLineHarmonicEquiv h p q (g.scalarMetricComparison h p q v)
  exact (hf v).trans (g.scalarMetricComparison_apply h p q v).symm

end ComplexGeometry.HermitianMetric
