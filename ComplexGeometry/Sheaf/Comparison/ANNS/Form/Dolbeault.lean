module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.SheafIso
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormDolbeault

/-!
# Dolbeault cohomology and holomorphic forms

On a compact Hausdorff complex manifold, smooth scalar forms of type
`(p,q)` compute the cohomology in degree `q` of the sheaf of holomorphic
`p`-forms, for all `p` and `q`.
-/

public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p q : ℕ)

/-- Holomorphic forms supply the coefficients for scalar forms. The first map
is given by values on tangent vectors. The second sends `w` to `w ⊗ 1` by
`omegaTrivial_inv_value`. -/
@[expose] def scalarFormCoefficients :
    FormCoefficients E M e (HolBundle.Line.trivial (coordinateAtlas E M e))
      (HolomorphicForm.moduleSheaf E M p) p :=
  (omegaIso E M e p).symm ≪≫ (Tangent.omegaTrivial (pure E M e) p).symm

variable [T2Space M] [CompactSpace M]

/-- Classes of scalar forms of type `(p,q)` are the cohomology in degree `q`
of the sheaf of holomorphic `p`-forms. -/
@[expose] def scalarDolbeaultEquiv :
    presentationDolbeaultCohomology (HolBundle.Line.trivial (coordinateAtlas E M e)).data p q ≃ₗ[ℂ]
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

end ComplexGeometry.ANNSComparison
