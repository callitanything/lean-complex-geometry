module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormHarmonic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.SheafIso

/-!
# Dolbeault cohomology and holomorphic forms

On a compact Hausdorff complex manifold, smooth scalar forms of type
`(p,q)` compute the cohomology in degree `q` of the sheaf of holomorphic
`p`-forms, for all `p` and `q`.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p q : ℕ)

/-- Holomorphic forms supply the coefficients for scalar forms. The first map
is given by values on tangent vectors. The values of `omegaTrivial`, and hence
the smooth form of type `(p,0)` representing a given holomorphic form, are not
computed here. -/
def scalarFormCoefficients :
    FormCoefficients E M e (HolBundle.Line.trivial (coordinateAtlas E M e))
      (HolomorphicForm.moduleSheaf E M p) p :=
  (omegaIso E M e p).symm ≪≫ (Tangent.omegaTrivial (pure E M e) p).symm

variable [T2Space M] [CompactSpace M]

/-- Classes of scalar forms of type `(p,q)` are the cohomology in degree `q`
of the sheaf of holomorphic `p`-forms. -/
def scalarDolbeaultEquiv :
    Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E M e)).data p q ≃ₗ[ℂ]
      moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  formDolbeaultEquiv E M e (scalarFormCoefficients E M e p) q

/-- The cohomology of the sheaf of holomorphic `p`-forms is finite-dimensional. -/
theorem finiteDimensional_holomorphicForm_cohomology :
    FiniteDimensional ℂ (moduleCohomology (HolomorphicForm.moduleSheaf E M p) q) := by
  let c : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact (scalarFormCoefficients E M c p).finiteDimensional_cohomology E M c q

variable {p q} in
/-- The cohomology vanishes when either degree exceeds the dimension. -/
theorem subsingleton_holomorphicForm_cohomology
    (h : Module.finrank ℂ E < p ∨ Module.finrank ℂ E < q) :
    Subsingleton (moduleCohomology (HolomorphicForm.moduleSheaf E M p) q) := by
  let c : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact (scalarFormCoefficients E M c p).subsingleton_cohomology E M c h

/-- Every class has a unique harmonic representative of type `(p,q)` for the
chosen metrics. -/
theorem existsUnique_scalarHarmonic (g : Fundamental.Metric (pure E M e))
    (h : (HolBundle.Line.trivial (coordinateAtlas E M e)).data.Metric)
    (u : moduleCohomology (HolomorphicForm.moduleSheaf E M p) q) :
    ∃! v, formHarmonicEquiv E M e g h (scalarFormCoefficients E M e p) q v = u :=
  existsUnique_formHarmonic E M e g h _ q u

end ComplexGeometry.ANNSComparison
