module

public import ComplexGeometry.Sheaf.Dolbeault.Bundle
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.BundleFunction
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Bundle

/-!
# Bundle-valued Dolbeault classes and sheaf cohomology

On a compact Hausdorff complex manifold, Dolbeault classes with coefficients
in a locally framed module compute cohomology of the sheaf of holomorphic
forms tensored with that module. The model and manifold lie in `Type` as
required by the comparison with the sheaf of holomorphic forms.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r) [T2Space M] [CompactSpace M]

/-- Bundle-valued Dolbeault classes compute cohomology of `Ωᵖ ⊗ N`. -/
@[expose] def bundleDolbeaultSheafEquiv (p q : ℕ) : bundleDolbeaultCohomology E M N hf p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.coefficientSheaf p N) q :=
  bundleDolbeaultEquiv E M (modelCoordinates E) p N hf q

/-- In degree zero the two cohomology comparisons agree through the canonical
identification of `Ω⁰ ⊗ N` with `N`. -/
theorem bundleDolbeaultSheafEquiv_zero (q : ℕ)
    (v : bundleDolbeaultCohomology E M N hf 0 q) :
    moduleCohomologyMap q (HolomorphicForm.coefficientZeroIso N).hom
        (bundleDolbeaultSheafEquiv E M N hf 0 q v) =
      bundleDolbeaultZeroEquiv E M N hf q v :=
  bundleDolbeaultEquiv_zero E M (modelCoordinates E) N hf q v

end ComplexGeometry
